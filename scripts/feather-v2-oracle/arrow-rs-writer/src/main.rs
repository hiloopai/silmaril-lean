//! Usage: feather-v2-arrow-rs-writer OUT
//!
//! One record batch with the four-row (n: int32, text: utf8) table. The first
//! text value is "one" repeated 40 times, so that the text data buffer
//! compresses. IPC alignment is 8, the Arrow file format's padding.
use std::{fs::File, sync::Arc};
use arrow_array::{ArrayRef, Int32Array, RecordBatch, StringArray};
use arrow_ipc::{writer::{FileWriter, IpcWriteOptions}, CompressionType};
use arrow_schema::{DataType, Field, Schema};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let schema = Arc::new(Schema::new(vec![
        Field::new("n", DataType::Int32, true),
        Field::new("text", DataType::Utf8, true),
    ]));
    let long = "one".repeat(40);
    let n: ArrayRef = Arc::new(Int32Array::from(vec![Some(1), None, Some(-7), Some(2147483647)]));
    let text: ArrayRef = Arc::new(StringArray::from(vec![Some(long.as_str()), Some(""), None, Some("é")]));
    let batch = RecordBatch::try_new(schema.clone(), vec![n, text]).unwrap();
    let options = IpcWriteOptions::try_new(8, false, arrow_ipc::MetadataVersion::V5).unwrap().try_with_compression(Some(CompressionType::LZ4_FRAME)).unwrap();
    let file = File::create(&args[1]).unwrap();
    let mut writer = FileWriter::try_new_with_options(file, &schema, options).unwrap();
    writer.write(&batch).unwrap();
    writer.finish().unwrap();
}
