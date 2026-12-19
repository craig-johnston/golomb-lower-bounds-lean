import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28280 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28281 : Forces 17 181 12 [1,3,11,0,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step51553 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step51554 : Forces 17 181 13 [1,3,12,11,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step51555 : Forces 17 181 13 [1,3,0,11,12,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step71036 : Forces 17 181 14 [1,3,0,11,0,12,0,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71037 : Forces 17 181 14 [1,3,13,11,0,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71038 : Forces 17 181 14 [1,3,0,11,13,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(95,p 0x2141ac426ad464c4a0b94730939441c83c618830c2),(95,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(96,p 0x2141ac3e6ad464c4a0a94730939441c834618830c2),(190,p 0x2141ac3e6ad464c4a0a92730839441c834618830c2),(95,p 0x2141ac3e6ad464c4a0a92730839439c834618830c2),(96,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(95,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(95,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step106727 : Forces 17 181 16 [1,3,0,11,0,12,13,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106728 : Forces 17 181 16 [1,3,15,11,0,12,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x109cd619316a2a525025271e3148),(527,p 0x74d6b0c98b51529281a2948),(789,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step106729 : Forces 17 181 16 [1,3,0,11,15,12,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106730 : Forces 17 181 16 [1,3,0,11,0,12,13,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106731 : Forces 17 181 16 [1,3,0,11,0,12,13,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step106732 : Forces 17 181 16 [1,3,0,11,0,12,13,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step86469 : Forces 17 181 15 [1,3,0,11,0,12,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106728⟩, True.intro⟩, step106729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106730⟩, True.intro⟩, step106731⟩, True.intro⟩, step106732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71039 : Forces 17 181 14 [1,3,0,11,0,12,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86469
  decide +kernel

theorem step71040 : Forces 17 181 14 [1,3,0,11,0,12,0,10,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step71041 : Forces 17 181 14 [1,3,0,11,0,12,0,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(185,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(139,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(185,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(232,p 0x74d6b0a92941120e61a294824418820c2),(139,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step71042 : Forces 17 181 14 [1,3,0,11,0,12,0,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step51556 : Forces 17 181 13 [1,3,0,11,0,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71037⟩, True.intro⟩, step71038⟩, True.intro⟩, step71039⟩, True.intro⟩, step71040⟩, True.intro⟩, step71041⟩, True.intro⟩, step71042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71043 : Forces 17 181 14 [1,3,0,11,0,0,12,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step71044 : Forces 17 181 14 [1,3,13,11,0,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71045 : Forces 17 181 14 [1,3,0,11,13,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step106733 : Forces 17 181 16 [1,3,0,11,0,13,12,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106734 : Forces 17 181 16 [1,3,15,11,0,13,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x109cd619316a2a525025271e3148),(527,p 0x74d6b0c98b51529281a2948),(789,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step106735 : Forces 17 181 16 [1,3,0,11,15,13,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106736 : Forces 17 181 16 [1,3,0,11,0,13,12,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step106737 : Forces 17 181 16 [1,3,0,11,0,13,12,10,0,8,15,6,0,9,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(476,p 0x4a521c318818c2),(239,p 0x4a52)] ?_
  decide +kernel

theorem step106738 : Forces 17 181 16 [1,3,0,11,0,13,12,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step86470 : Forces 17 181 15 [1,3,0,11,0,13,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106734⟩, True.intro⟩, step106735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106736⟩, True.intro⟩, step106737⟩, True.intro⟩, step106738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71046 : Forces 17 181 14 [1,3,0,11,0,13,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86470
  decide +kernel

theorem step71047 : Forces 17 181 14 [1,3,0,11,0,0,12,10,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(320,p 0x2141ac3a6ad4316918b40b59caa239482c518828c2),(228,p 0x10a0d61b316a18b48b5a0aa239482c518828c2),(320,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(274,p 0x84d6b0c98b50b5a489e294824418820c2),(45,p 0x6cd6b0c98b50b5a489a294824418820c2),(46,p 0x366b5864c5a8796294824418820c2)] ?_
  decide +kernel

theorem step71048 : Forces 17 181 14 [1,3,0,11,0,0,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step71049 : Forces 17 181 14 [1,3,0,11,0,0,12,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step51557 : Forces 17 181 13 [1,3,0,11,0,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71044⟩, True.intro⟩, step71045⟩, step71046⟩, True.intro⟩, True.intro⟩, step71047⟩, True.intro⟩, step71048⟩, True.intro⟩, step71049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51558 : Forces 17 181 13 [1,3,0,11,0,0,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(158,p 0x42835884d5a862d231682eaa6394834618830c2),(114,p 0x42835874d5a862d231682aaa2394834618830c2),(58,p 0x42835874d5a862d231682aaa2394834518828c2),(100,p 0x4283586cc5a862d231682aaa2394834518828c2),(401,p 0x4283586cc5a862d231682aa9e31482c518828c2),(14,p 0x4283586cc5a862d231682a99e31482c518828c2),(144,p 0x4283586cc5a862d22d682a99e31482c518828c2),(14,p 0x4283586cc5a862d22d682a89a31482c518828c2)] ?_
  decide +kernel

theorem step51559 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10002 [(132,p 0x42835841ab20d51b312832aa641483c718838c2),(56,p 0x42835841ab20d51b312832aa6414834618830c2),(207,p 0x42835841ab20d51b312832aa2414834618830c2),(132,p 0x42835841ab20d519312832aa2414834618830c2),(57,p 0x42835841ab1ad51931282eaa2394834618830c2),(433,p 0x1ad69525282279a294824418820c2)] ?_
  decide +kernel

theorem step51560 : Forces 17 181 13 [1,3,0,11,0,0,0,10,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step28282 : Forces 17 181 12 [1,3,0,11,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51554⟩, True.intro⟩, step51555⟩, step51556⟩, step51557⟩, True.intro⟩, step51558⟩, True.intro⟩, step51559⟩, True.intro⟩, step51560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51561 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step51562 : Forces 17 181 13 [1,3,12,0,11,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step51563 : Forces 17 181 13 [1,3,0,12,11,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step71050 : Forces 17 181 14 [1,3,0,0,11,12,0,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step71051 : Forces 17 181 14 [1,3,13,0,11,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71052 : Forces 17 181 14 [1,3,0,13,11,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(95,p 0x2141ac426ad464c4a0b94730939441c83c618830c2),(95,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(96,p 0x2141ac3e6ad464c4a0a94730939441c834618830c2),(190,p 0x2141ac3e6ad464c4a0a92730839441c834618830c2),(95,p 0x2141ac3e6ad464c4a0a92730839439c834618830c2),(96,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(95,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(95,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step71053 : Forces 17 181 14 [1,3,0,0,11,12,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step71054 : Forces 17 181 14 [1,3,0,0,11,12,0,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step71055 : Forces 17 181 14 [1,3,0,0,11,12,0,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(171,p 0x2141ac20d5906a8c98941728e61272913c718838c2),(513,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(427,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step71056 : Forces 17 181 14 [1,3,0,0,11,12,0,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step51564 : Forces 17 181 13 [1,3,0,0,11,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71051⟩, step71052⟩, True.intro⟩, True.intro⟩, step71053⟩, True.intro⟩, step71054⟩, True.intro⟩, step71055⟩, True.intro⟩, step71056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71057 : Forces 17 181 14 [1,3,0,0,11,0,12,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step71058 : Forces 17 181 14 [1,3,13,0,11,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71059 : Forces 17 181 14 [1,3,0,13,11,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step71060 : Forces 17 181 14 [1,3,0,0,11,13,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step71061 : Forces 17 181 14 [1,3,0,0,11,0,12,10,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0a90628d2c518828c2)] ?_
  decide +kernel

theorem step71062 : Forces 17 181 14 [1,3,0,0,11,0,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2141ac20d5906a8d98940c49ca92629134618830c2),(513,p 0x1ad68a4a478c62891c318818c2),(769,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step71063 : Forces 17 181 14 [1,3,0,0,11,0,12,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step51565 : Forces 17 181 13 [1,3,0,0,11,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71058⟩, step71059⟩, True.intro⟩, step71060⟩, True.intro⟩, True.intro⟩, step71061⟩, True.intro⟩, step71062⟩, True.intro⟩, step71063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51566 : Forces 17 181 13 [1,3,0,0,11,0,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(444,p 0x42835884d5a862d231682ea92628f34618830c2),(112,p 0x4283586cc5a862d231682aa90628d2c518828c2),(111,p 0x4283586cc5a862d22d682aa90628d2c518828c2),(111,p 0x4283586cc5a862d22d682a990628d2c518828c2),(111,p 0x2141ac3662d431692a88e628d2c518828c2),(222,p 0x1ad68b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step51567 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(155,p 0x42835841ab20d519312832a92629134618830c2),(78,p 0x42835841ab1cd519312832a92628f34618830c2),(387,p 0x42835841ab1cd519312832990628f34618830c2),(78,p 0x42835841ab1ad51931282e990628f34618830c2),(542,p 0x94a488c63091c318818c2)] ?_
  decide +kernel

theorem step51568 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step28283 : Forces 17 181 12 [1,3,0,0,11,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51562⟩, step51563⟩, True.intro⟩, step51564⟩, step51565⟩, True.intro⟩, step51566⟩, True.intro⟩, step51567⟩, True.intro⟩, step51568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51569 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step51570 : Forces 17 181 13 [1,3,12,0,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step71064 : Forces 17 181 14 [1,3,0,12,0,11,0,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71065 : Forces 17 181 14 [1,3,13,12,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71066 : Forces 17 181 14 [1,3,0,12,13,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(95,p 0x2141ac426ad464c4a0b94730939441c83c618830c2),(95,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(96,p 0x2141ac3e6ad464c4a0a94730939441c834618830c2),(190,p 0x2141ac3e6ad464c4a0a92730839441c834618830c2),(95,p 0x2141ac3e6ad464c4a0a92730839439c834618830c2),(96,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(95,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(95,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step106739 : Forces 17 181 16 [1,3,0,12,0,11,13,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106740 : Forces 17 181 16 [1,3,15,12,0,11,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x109cd619316a2a525025271e3148),(527,p 0x74d6b0c98b51529281a2948),(789,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step106741 : Forces 17 181 16 [1,3,0,12,15,11,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106742 : Forces 17 181 16 [1,3,0,12,0,11,13,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step106743 : Forces 17 181 16 [1,3,0,12,0,11,13,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step106744 : Forces 17 181 16 [1,3,0,12,0,11,13,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step86471 : Forces 17 181 15 [1,3,0,12,0,11,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106740⟩, True.intro⟩, step106741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106742⟩, True.intro⟩, step106743⟩, True.intro⟩, step106744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71067 : Forces 17 181 14 [1,3,0,12,0,11,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86471
  decide +kernel

theorem step71068 : Forces 17 181 14 [1,3,0,12,0,11,0,10,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(455,p 0x2141ac3a6ad4316918b41528e622394834518828c2),(151,p 0x109cd619316a16b49320e61a314824418820c2),(152,p 0x74d6b0c98b51320e61a294824418820c2),(151,p 0x39ce)] ?_
  decide +kernel

theorem step71069 : Forces 17 181 14 [1,3,0,12,0,11,0,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac20d5906a8d9894192ce62641483c718838c2),(185,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(139,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(185,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(232,p 0x74d6b0a92941120e61a294824418820c2),(139,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step71070 : Forces 17 181 14 [1,3,0,12,0,11,0,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step51571 : Forces 17 181 13 [1,3,0,12,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71065⟩, True.intro⟩, step71066⟩, True.intro⟩, step71067⟩, True.intro⟩, step71068⟩, True.intro⟩, step71069⟩, True.intro⟩, step71070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71071 : Forces 17 181 14 [1,3,0,0,12,11,0,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step71072 : Forces 17 181 14 [1,3,13,0,12,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71073 : Forces 17 181 14 [1,3,0,13,12,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(95,p 0x2141ac426ad464c4a0b94730939441c83c618830c2),(95,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(96,p 0x2141ac3e6ad464c4a0a94730939441c834618830c2),(190,p 0x2141ac3e6ad464c4a0a92730839441c834618830c2),(95,p 0x2141ac3e6ad464c4a0a92730839439c834618830c2),(96,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(95,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(95,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step71074 : Forces 17 181 14 [1,3,0,0,12,11,13,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step71075 : Forces 17 181 14 [1,3,0,0,12,11,0,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step71076 : Forces 17 181 14 [1,3,0,0,12,11,0,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(171,p 0x2141ac20d5906a8c98941728e61272913c718838c2),(513,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(427,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step71077 : Forces 17 181 14 [1,3,0,0,12,11,0,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step51572 : Forces 17 181 13 [1,3,0,0,12,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71072⟩, step71073⟩, True.intro⟩, True.intro⟩, step71074⟩, True.intro⟩, step71075⟩, True.intro⟩, step71076⟩, True.intro⟩, step71077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71078 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step71079 : Forces 17 181 14 [1,3,13,0,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106745 : Forces 17 181 16 [1,3,0,13,0,11,12,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106746 : Forces 17 181 16 [1,3,15,13,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x109cd619316a2a525025271e3148),(527,p 0x74d6b0c98b51529281a2948),(789,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step106747 : Forces 17 181 16 [1,3,0,13,15,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106748 : Forces 17 181 16 [1,3,0,13,0,11,12,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step106749 : Forces 17 181 16 [1,3,0,13,0,11,12,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step106750 : Forces 17 181 16 [1,3,0,13,0,11,12,10,0,8,0,6,15,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step86472 : Forces 17 181 15 [1,3,0,13,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106746⟩, True.intro⟩, step106747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106748⟩, True.intro⟩, step106749⟩, True.intro⟩, step106750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71080 : Forces 17 181 14 [1,3,0,13,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86472
  decide +kernel

theorem step106751 : Forces 17 181 16 [1,3,0,0,13,11,12,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159064 : Forces 17 181 18 [1,3,15,0,13,11,12,10,0,8,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159065 : Forces 17 181 18 [1,3,15,17,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step159066 : Forces 17 181 18 [1,3,15,0,13,11,12,10,17,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10a0d61b316a18b48b5a068a41852082902),(526,p 0x6b5a64b5a82108)] ?_
  decide +kernel

theorem step159067 : Forces 17 181 18 [1,3,15,0,13,11,12,10,0,8,17,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159068 : Forces 17 181 18 [1,3,15,0,13,11,12,10,0,8,0,6,17,9,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step134168 : Forces 17 181 17 [1,3,15,0,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159066⟩, True.intro⟩, step159067⟩, True.intro⟩, step159068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106752 : Forces 17 181 16 [1,3,15,0,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step134168
  decide +kernel

theorem step106753 : Forces 17 181 16 [1,3,0,15,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106754 : Forces 17 181 16 [1,3,0,0,13,11,12,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step106755 : Forces 17 181 16 [1,3,0,0,13,11,12,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step106756 : Forces 17 181 16 [1,3,0,0,13,11,12,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step86473 : Forces 17 181 15 [1,3,0,0,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106752⟩, step106753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106754⟩, True.intro⟩, step106755⟩, True.intro⟩, step106756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71081 : Forces 17 181 14 [1,3,0,0,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86473
  decide +kernel

theorem step71082 : Forces 17 181 14 [1,3,0,0,0,11,12,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step71083 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 9999 [(129,p 0x2141ac20d5906a8d98940c49c5a4c4d13c618830c2),(129,p 0x2141ac20d5906a8c98940b49c524c4d134618830c2),(258,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(129,p 0x2141ac20d58d6a8c98940b49c524c44f34618830c2),(710,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step71084 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step51573 : Forces 17 181 13 [1,3,0,0,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71079⟩, step71080⟩, step71081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71082⟩, True.intro⟩, step71083⟩, True.intro⟩, step71084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51574 : Forces 17 181 13 [1,3,0,0,0,11,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step51575 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 9997 [(69,p 0x42835841ab20d51b31283259cc4d134618830c2),(219,p 0x42835841ab1ed51931282e51cc4cf34618830c2),(82,p 0x42835841ab1ed51931282e51cc44f34618830c2),(288,p 0x42835841ab1ad51931282e51cc44f34618830c2),(69,p 0xe9ad61525282241cc34b24418820c2),(110,p 0xd9ad61525282241cc34b24418820c2),(68,p 0xd9ad61525282241cc34924418820c2),(206,p 0x25292239cc3491c318818c2)] ?_
  decide +kernel

theorem step51576 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28284 : Forces 17 181 12 [1,3,0,0,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51570⟩, step51571⟩, step51572⟩, True.intro⟩, step51573⟩, True.intro⟩, step51574⟩, True.intro⟩, step51575⟩, True.intro⟩, step51576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51577 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51578 : Forces 17 181 13 [1,3,12,0,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step71085 : Forces 17 181 14 [1,3,0,12,0,0,11,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step71086 : Forces 17 181 14 [1,3,13,12,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71087 : Forces 17 181 14 [1,3,0,12,13,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step106757 : Forces 17 181 16 [1,3,0,12,0,13,11,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106758 : Forces 17 181 16 [1,3,15,12,0,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x109cd619316a2a525025271e3148),(527,p 0x74d6b0c98b51529281a2948),(789,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step106759 : Forces 17 181 16 [1,3,0,12,15,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106760 : Forces 17 181 16 [1,3,0,12,0,13,11,10,15,8,0,6,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a862d2316822394834518828c2),(1,p 0x4283586cc5a862d22d681e39482c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step106761 : Forces 17 181 16 [1,3,0,12,0,13,11,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106762 : Forces 17 181 16 [1,3,0,12,0,13,11,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step86474 : Forces 17 181 15 [1,3,0,12,0,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106758⟩, True.intro⟩, step106759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106760⟩, True.intro⟩, step106761⟩, True.intro⟩, step106762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71088 : Forces 17 181 14 [1,3,0,12,0,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86474
  decide +kernel

theorem step71089 : Forces 17 181 14 [1,3,0,12,0,0,11,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step71090 : Forces 17 181 14 [1,3,0,12,0,0,11,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step71091 : Forces 17 181 14 [1,3,0,12,0,0,11,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step51579 : Forces 17 181 13 [1,3,0,12,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71086⟩, True.intro⟩, step71087⟩, step71088⟩, True.intro⟩, True.intro⟩, step71089⟩, True.intro⟩, step71090⟩, True.intro⟩, step71091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71092 : Forces 17 181 14 [1,3,0,0,12,0,11,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step71093 : Forces 17 181 14 [1,3,13,0,12,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step71094 : Forces 17 181 14 [1,3,0,13,12,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(106,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(159,p 0x2141ac3a6ad464c4a0524e4c8314398834518828c2),(476,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(158,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(106,p 0xd6b4c98b51525281e318a24418820c2)] ?_
  decide +kernel

theorem step106763 : Forces 17 181 16 [1,3,0,0,12,13,11,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159069 : Forces 17 181 18 [1,3,15,0,12,13,11,10,0,8,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159070 : Forces 17 181 18 [1,3,15,17,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step159071 : Forces 17 181 18 [1,3,15,0,12,13,11,10,17,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step159072 : Forces 17 181 18 [1,3,15,0,12,13,11,10,0,8,17,6,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step159073 : Forces 17 181 18 [1,3,15,0,12,13,11,10,0,8,0,6,17,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262502d2714930949478c41862083102),(4,p 0x109ab5192d2816938a49878c41862083102),(12,p 0xe9ab5192d2814938949878c41852082902),(8,p 0x64c5a8b94940949c58841842082102),(4,p 0xc96b50a4a42108),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step134169 : Forces 17 181 17 [1,3,15,0,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159071⟩, True.intro⟩, step159072⟩, True.intro⟩, step159073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106764 : Forces 17 181 16 [1,3,15,0,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step134169
  decide +kernel

theorem step106765 : Forces 17 181 16 [1,3,0,15,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106766 : Forces 17 181 16 [1,3,0,0,12,13,11,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step106767 : Forces 17 181 16 [1,3,0,0,12,13,11,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106768 : Forces 17 181 16 [1,3,0,0,12,13,11,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step86475 : Forces 17 181 15 [1,3,0,0,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106764⟩, step106765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106766⟩, True.intro⟩, step106767⟩, True.intro⟩, step106768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71095 : Forces 17 181 14 [1,3,0,0,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86475
  decide +kernel

theorem step71096 : Forces 17 181 14 [1,3,0,0,12,0,11,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step71097 : Forces 17 181 14 [1,3,0,0,12,0,11,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step71098 : Forces 17 181 14 [1,3,0,0,12,0,11,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step51580 : Forces 17 181 13 [1,3,0,0,12,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71093⟩, step71094⟩, True.intro⟩, step71095⟩, True.intro⟩, True.intro⟩, step71096⟩, True.intro⟩, step71097⟩, True.intro⟩, step71098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71099 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step71100 : Forces 17 181 14 [1,3,13,0,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 13 16 16 ?_
  decide +kernel

theorem step106769 : Forces 17 181 16 [1,3,0,13,0,12,11,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106770 : Forces 17 181 16 [1,3,15,13,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9998 [(263,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(526,p 0x109cd619316a2a525025271e3148),(527,p 0x74d6b0c98b51529281a2948),(789,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step106771 : Forces 17 181 16 [1,3,0,13,15,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106772 : Forces 17 181 16 [1,3,0,13,0,12,11,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step106773 : Forces 17 181 16 [1,3,0,13,0,12,11,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106774 : Forces 17 181 16 [1,3,0,13,0,12,11,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step86476 : Forces 17 181 15 [1,3,0,13,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106770⟩, True.intro⟩, step106771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106772⟩, True.intro⟩, step106773⟩, True.intro⟩, step106774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71101 : Forces 17 181 14 [1,3,0,13,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86476
  decide +kernel

theorem step106775 : Forces 17 181 16 [1,3,0,0,13,12,11,10,0,8,0,6,0,9,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159074 : Forces 17 181 18 [1,3,15,0,13,12,11,10,0,8,0,6,0,9,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159075 : Forces 17 181 18 [1,3,15,17,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step159076 : Forces 17 181 18 [1,3,15,0,13,12,11,10,17,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step159077 : Forces 17 181 18 [1,3,15,0,13,12,11,10,0,8,17,6,0,9,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159078 : Forces 17 181 18 [1,3,15,0,13,12,11,10,0,8,0,6,17,9,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step134170 : Forces 17 181 17 [1,3,15,0,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159076⟩, True.intro⟩, step159077⟩, True.intro⟩, step159078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106776 : Forces 17 181 16 [1,3,15,0,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 16 ?_ step134170
  decide +kernel

theorem step106777 : Forces 17 181 16 [1,3,0,15,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10001 [(278,p 0x8506b109cb519312816938a4984a4a3c718838c2),(278,p 0x8506b109ab519312816938a4984a4a34618830c2),(277,p 0x2141ac3662d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step106778 : Forces 17 181 16 [1,3,0,0,13,12,11,10,15,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step106779 : Forces 17 181 16 [1,3,0,0,13,12,11,10,0,8,15,6,0,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step106780 : Forces 17 181 16 [1,3,0,0,13,12,11,10,0,8,0,6,15,9,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step86477 : Forces 17 181 15 [1,3,0,0,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step106775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106776⟩, step106777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106778⟩, True.intro⟩, step106779⟩, True.intro⟩, step106780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71102 : Forces 17 181 14 [1,3,0,0,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine advance 13 15 ?_ step86477
  decide +kernel

theorem step71103 : Forces 17 181 14 [1,3,0,0,0,12,11,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step71104 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step71105 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 8 11 15 33 ?_
  decide +kernel

theorem step51581 : Forces 17 181 13 [1,3,0,0,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step71099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71100⟩, step71101⟩, step71102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71103⟩, True.intro⟩, step71104⟩, True.intro⟩, step71105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51582 : Forces 17 181 13 [1,3,0,0,0,0,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step51583 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10003 [(222,p 0x42835841ab20d51931281893954d134618830c2),(222,p 0x42835841ab20d519312818939545134618830c2),(223,p 0x42835841ab1ad519312816939544f34618830c2),(666,p 0x12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51584 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step28285 : Forces 17 181 12 [1,3,0,0,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step51577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51578⟩, step51579⟩, step51580⟩, step51581⟩, True.intro⟩, True.intro⟩, step51582⟩, True.intro⟩, step51583⟩, True.intro⟩, step51584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28286 : Forces 17 181 12 [1,3,0,0,0,0,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(325,p 0x8506b109ab50c5a462d05d54cf34618830c2),(65,p 0x8506b0d98b50c5a462d055544f34518828c2),(86,p 0x8506b0d98b50c5a462d055344d2c518828c2),(347,p 0x8506b0d98b50c5a462d05533cd2c518828c2),(64,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(22,p 0x4283586cc5a85ad25533cb24418820c2),(65,p 0x42835864c5a85ad25533cb24418820c2),(152,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step28287 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(290,p 0x8506b0835641aa3262506554d134618830c2),(72,p 0x8506b0835641aa32625065545134618830c2),(290,p 0x8506b0835635aa3262505d544f34618830c2),(145,p 0x1b35ac2a4a5044f34b24418820c2),(145,p 0xd6b44a5244d2c91c318818c2),(145,p 0x4a5244d2c91c318818c2),(145,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28288 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11329 : Forces 17 181 11 [1,3,0,0,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step28280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28281⟩, step28282⟩, step28283⟩, step28284⟩, step28285⟩, True.intro⟩, step28286⟩, True.intro⟩, step28287⟩, True.intro⟩, step28288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
