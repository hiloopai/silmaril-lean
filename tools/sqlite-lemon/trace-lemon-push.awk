# Add observation calls to the pinned no-recovery parser. Match all anchors
# exactly once, including the two exit sites. The original C remains intact.
/^(SQLITE_PRIVATE )?void (sqlite3Parser|PushDemo)\($/ { push = 1 }
push && /^  assert\( yypParser->yytos!=0 \);$/ {
  print
  print "#if !defined(YYNOERRORRECOVERY) || defined(YYERRORSYMBOL)"
  print "#error This probe requires the no-recovery profile without an error symbol"
  print "#endif"
  print "  PUSH_TRACE_BEGIN(yypParser, yymajor, yyminor);"
  begin++
  next
}
/^      yyact = yy_reduce\(yypParser,yyruleno,yymajor,yyminor / {
  print "      PUSH_TRACE_REDUCE(yyruleno, yymajor, yyminor);"
  print
  print "      if( yyact>=YY_MIN_REDUCE ) PUSH_TRACE(\"goto-pending\\n\");"
  reduce++
  next
}
/^  yytos->minor.yy0 = yyMinor;$/ {
  print
  print "  PUSH_TRACE(\"shift %d\\n\", (int)yyMajor);"
  shift++
  next
}
/^   while\( yypParser->yytos>yypParser->yystack \) yy_pop_parser_stack\(yypParser\);$/ {
  print
  print "   PUSH_TRACE(\"overflow\\n\");"
  overflow++
  next
}
/^  yy_destructor\(pParser, yytos->major, &yytos->minor\);$/ {
  print "  PUSH_TRACE(\"discard %d\\n\", (int)yytos->major);"
  pop++
}
push && /^      yy_accept\(yypParser\);$/ {
  print "      PUSH_TRACE(\"accept\\n\");"
  print
  print "      PUSH_TRACE_END(yypParser);"
  accept++
  next
}
push && /^#elif defined\(YYNOERRORRECOVERY\)$/ { no_recovery = 1 }
no_recovery && /^      yy_syntax_error\(yypParser,yymajor, yyminor\);$/ {
  print "      PUSH_TRACE(\"syntax-error\\n\");"
  error++
}
no_recovery && /^      yy_destructor\(yypParser,\(YYCODETYPE\)yymajor,&yyminorunion\);$/ {
  print "      PUSH_TRACE(\"discard-input\\n\");"
  no_recovery = 0
  discard++
}
push && /^    assert\( yypParser->yytos>=yypParser->yystack \);$/ { loop = 1 }
push && loop && /^#ifndef NDEBUG$/ && discard == 1 {
  print "  PUSH_TRACE_END(yypParser);"
  push = 0
  finish++
}
{ print }
END {
  if (begin != 1 || reduce != 1 || shift != 1 || overflow != 1 || pop != 1 ||
      accept != 1 || error != 1 || discard != 1 || finish != 1 || push) exit 1
}
