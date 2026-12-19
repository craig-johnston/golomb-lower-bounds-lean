import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25007 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25008 : Forces 17 181 12 [1,3,11,0,0,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step25009 : Forces 17 181 12 [1,3,0,11,0,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(370,p 0x8506b109cb51931282eaa2414834618830c2),(371,p 0x8506b0d98b5192d282a9a239482c518828c2),(185,p 0x84d6b0c98b51529282289a294824418820c2),(185,p 0x74d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step46226 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step46227 : Forces 17 181 13 [1,3,12,0,11,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step46228 : Forces 17 181 13 [1,3,0,12,11,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10005 [(312,p 0x42835874d5a8c9894174c8314398834618830c2),(313,p 0x42835874d5a8c9694154c8314398834518828c2),(313,p 0x4283586cd5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step66788 : Forces 17 181 14 [1,3,0,0,11,12,0,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66789 : Forces 17 181 14 [1,3,13,0,11,12,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66790 : Forces 17 181 14 [1,3,0,13,11,12,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step82643 : Forces 17 181 15 [1,3,0,0,11,12,13,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step82644 : Forces 17 181 15 [1,3,14,0,11,12,13,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82645 : Forces 17 181 15 [1,3,0,14,11,12,13,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step82646 : Forces 17 181 15 [1,3,0,0,11,12,13,8,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step82647 : Forces 17 181 15 [1,3,0,0,11,12,13,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step82648 : Forces 17 181 15 [1,3,0,0,11,12,13,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step66791 : Forces 17 181 14 [1,3,0,0,11,12,13,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82644⟩, step82645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82646⟩, True.intro⟩, step82647⟩, True.intro⟩, step82648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66792 : Forces 17 181 14 [1,3,0,0,11,12,0,8,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66793 : Forces 17 181 14 [1,3,0,0,11,12,0,8,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9995 [(52,p 0x2141ac20d5906a8c9894192ce614729144818840c2),(210,p 0x2141ac20d5906a8c98941728e612729134618830c2),(53,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(315,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(52,p 0x2141ac1ad58d6a8c96941524e610728f34618830c2),(499,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step66794 : Forces 17 181 14 [1,3,0,0,11,12,0,8,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step46229 : Forces 17 181 13 [1,3,0,0,11,12,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66789⟩, step66790⟩, True.intro⟩, True.intro⟩, step66791⟩, True.intro⟩, step66792⟩, True.intro⟩, step66793⟩, True.intro⟩, step66794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66795 : Forces 17 181 14 [1,3,0,0,11,0,12,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step66796 : Forces 17 181 14 [1,3,13,0,11,0,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66797 : Forces 17 181 14 [1,3,0,13,11,0,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step82649 : Forces 17 181 15 [1,3,0,0,11,13,12,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step82650 : Forces 17 181 15 [1,3,14,0,11,13,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82651 : Forces 17 181 15 [1,3,0,14,11,13,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step82652 : Forces 17 181 15 [1,3,0,0,11,13,12,8,14,6,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step82653 : Forces 17 181 15 [1,3,0,0,11,13,12,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step82654 : Forces 17 181 15 [1,3,0,0,11,13,12,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step66798 : Forces 17 181 14 [1,3,0,0,11,13,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82650⟩, step82651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82652⟩, True.intro⟩, step82653⟩, True.intro⟩, step82654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66799 : Forces 17 181 14 [1,3,0,0,11,0,12,8,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(351,p 0x2141ac366ad4316918b40b59ca92628f2c518828c2),(702,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(175,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step66800 : Forces 17 181 14 [1,3,0,0,11,0,12,8,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 10000 [(300,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac1cd58d6a8c98940b49c890628f2c518828c2),(331,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(30,p 0x2141ac1ad58d6a8c96940a49c890628d2c518828c2),(60,p 0x109ed60d6acc96940a49c890628d2c518828c2),(480,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step66801 : Forces 17 181 14 [1,3,0,0,11,0,12,8,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step46230 : Forces 17 181 13 [1,3,0,0,11,0,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66796⟩, step66797⟩, True.intro⟩, step66798⟩, True.intro⟩, True.intro⟩, step66799⟩, True.intro⟩, step66800⟩, True.intro⟩, step66801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46231 : Forces 17 181 13 [1,3,0,0,11,0,0,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(109,p 0x42835884d5a862d231682ea92629134618830c2),(108,p 0x42835884d5a862d231682ea92628f34618830c2),(109,p 0x42835874d5a862d231682ea92628f34618830c2),(109,p 0x42835874d5a862d231682aa92628f34518828c2),(108,p 0x42835874d5a862d231682a990628f34518828c2),(109,p 0x42835874d5a862d22d682a990628d2c518828c2),(109,p 0x4283586cd5a862d22d682a990628d2c518828c2),(109,p 0x4283586cc5a862d22d682a990628d2c518828c2),(326,p 0x1ad68b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step46232 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10003 [(298,p 0x42835841ab20d51931282ea92629134618830c2),(327,p 0x42835841ab1cd51931282ea90629134618830c2),(30,p 0x42835835ab1ad5192d282a890628d2c518828c2),(238,p 0x6b5a5494a088c630b1c318818c2),(119,p 0x6b5a5494a088c63091c318818c2),(238,p 0x94a488c63091c318818c2),(149,p 0x78c63091c318818c2)] ?_
  decide +kernel

theorem step46233 : Forces 17 181 13 [1,3,0,0,11,0,0,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step25010 : Forces 17 181 12 [1,3,0,0,11,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step46226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46227⟩, step46228⟩, True.intro⟩, step46229⟩, step46230⟩, True.intro⟩, step46231⟩, True.intro⟩, step46232⟩, True.intro⟩, step46233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46234 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step46235 : Forces 17 181 13 [1,3,12,0,0,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step46236 : Forces 17 181 13 [1,3,0,12,0,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 28 [(1,p 0x42835884e5a8c98941728e622414834618830c2),(1,p 0x4283586cd5a8c96941528e622394834518828c2),(1,p 0x3e6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step66802 : Forces 17 181 14 [1,3,0,0,12,11,0,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step66803 : Forces 17 181 14 [1,3,13,0,12,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66804 : Forces 17 181 14 [1,3,0,13,12,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step82655 : Forces 17 181 15 [1,3,0,0,12,11,13,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step82656 : Forces 17 181 15 [1,3,14,0,12,11,13,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82657 : Forces 17 181 15 [1,3,0,14,12,11,13,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82658 : Forces 17 181 15 [1,3,0,0,12,11,13,8,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step82659 : Forces 17 181 15 [1,3,0,0,12,11,13,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step82660 : Forces 17 181 15 [1,3,0,0,12,11,13,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step66805 : Forces 17 181 14 [1,3,0,0,12,11,13,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82656⟩, step82657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82658⟩, True.intro⟩, step82659⟩, True.intro⟩, step82660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66806 : Forces 17 181 14 [1,3,0,0,12,11,0,8,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step66807 : Forces 17 181 14 [1,3,0,0,12,11,0,8,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9995 [(52,p 0x2141ac20d5906a8c9894192ce614729144818840c2),(210,p 0x2141ac20d5906a8c98941728e612729134618830c2),(53,p 0x2141ac20d58d6a8c98941728e612729134618830c2),(315,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(52,p 0x2141ac1ad58d6a8c96941524e610728f34618830c2),(499,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step66808 : Forces 17 181 14 [1,3,0,0,12,11,0,8,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step46237 : Forces 17 181 13 [1,3,0,0,12,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66803⟩, step66804⟩, True.intro⟩, True.intro⟩, step66805⟩, True.intro⟩, step66806⟩, True.intro⟩, step66807⟩, True.intro⟩, step66808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66809 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66810 : Forces 17 181 14 [1,3,13,0,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82661 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82662 : Forces 17 181 15 [1,3,14,13,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82663 : Forces 17 181 15 [1,3,0,13,14,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82664 : Forces 17 181 15 [1,3,0,13,0,11,12,8,14,6,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step82665 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step82666 : Forces 17 181 15 [1,3,0,13,0,11,12,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step66811 : Forces 17 181 14 [1,3,0,13,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82662⟩, True.intro⟩, step82663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82664⟩, True.intro⟩, step82665⟩, True.intro⟩, step82666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82667 : Forces 17 181 15 [1,3,0,0,13,11,12,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step82668 : Forces 17 181 15 [1,3,14,0,13,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82669 : Forces 17 181 15 [1,3,0,14,13,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82670 : Forces 17 181 15 [1,3,0,0,13,11,12,8,14,6,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step82671 : Forces 17 181 15 [1,3,0,0,13,11,12,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step82672 : Forces 17 181 15 [1,3,0,0,13,11,12,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step66812 : Forces 17 181 14 [1,3,0,0,13,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82668⟩, step82669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82670⟩, True.intro⟩, step82671⟩, True.intro⟩, step82672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66813 : Forces 17 181 14 [1,3,0,0,0,11,12,8,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step66814 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a8d98940c49c5a4c4d13c618830c2),(1053,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step66815 : Forces 17 181 14 [1,3,0,0,0,11,12,8,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step46238 : Forces 17 181 13 [1,3,0,0,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66810⟩, step66811⟩, step66812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66813⟩, True.intro⟩, step66814⟩, True.intro⟩, step66815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46239 : Forces 17 181 13 [1,3,0,0,0,11,0,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 9997 [(317,p 0x42835874d5a862d231682a51cc44f34518828c2),(318,p 0x42835874d5a862d231682a51cc44d34518828c2),(317,p 0x4283586cc5a862d231682a51cc44d34518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46240 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(301,p 0x42835841ab20d51931283259cc4d134618830c2),(50,p 0x42835841ab1cd51931282e51cc45134618830c2),(251,p 0x42835841ab1ad51931282e51cc44f34618830c2),(50,p 0x42835841ab1ad51931282a49cc44f34618830c2),(150,p 0xe9ad61529282241cc34b24418820c2),(125,p 0x1ad6894a439ce2c91c318818c2),(301,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step46241 : Forces 17 181 13 [1,3,0,0,0,11,0,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25011 : Forces 17 181 12 [1,3,0,0,0,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step46234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46235⟩, step46236⟩, step46237⟩, True.intro⟩, step46238⟩, True.intro⟩, step46239⟩, True.intro⟩, step46240⟩, True.intro⟩, step46241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46242 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46243 : Forces 17 181 13 [1,3,12,0,0,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step46244 : Forces 17 181 13 [1,3,0,12,0,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(265,p 0x42835884e5a8c98940b49caa2414834618830c2),(493,p 0x4283586cd5a8c96940a49c9a239482c518828c2),(37,p 0x4283586cc5a8b94940a49c8a231482c518828c2),(341,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step66816 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step66817 : Forces 17 181 14 [1,3,13,0,12,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step66818 : Forces 17 181 14 [1,3,0,13,12,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(22,p 0x2141ac4282d46cc4a0624e5ca31441883c718838c2),(184,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(32,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(693,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(65,p 0xc96b50a4a4398c1c318818c2)] ?_
  decide +kernel

theorem step82673 : Forces 17 181 15 [1,3,0,0,12,13,11,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step82674 : Forces 17 181 15 [1,3,14,0,12,13,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82675 : Forces 17 181 15 [1,3,0,14,12,13,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82676 : Forces 17 181 15 [1,3,0,0,12,13,11,8,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step82677 : Forces 17 181 15 [1,3,0,0,12,13,11,8,0,6,14,9,0,10,5,2] [] Required := by
  refine priced 10006 [(444,p 0x10a0d6106ac835464c4a0624e2d2614929144718838c2),(149,p 0x8506b0835641aa3262502d2714930f2c518828c2),(518,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step82678 : Forces 17 181 15 [1,3,0,0,12,13,11,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step66819 : Forces 17 181 14 [1,3,0,0,12,13,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82674⟩, step82675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82676⟩, True.intro⟩, step82677⟩, True.intro⟩, step82678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66820 : Forces 17 181 14 [1,3,0,0,12,0,11,8,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66821 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66822 : Forces 17 181 14 [1,3,0,0,12,0,11,8,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step46245 : Forces 17 181 13 [1,3,0,0,12,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66817⟩, step66818⟩, True.intro⟩, step66819⟩, True.intro⟩, True.intro⟩, step66820⟩, True.intro⟩, step66821⟩, True.intro⟩, step66822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66823 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step66824 : Forces 17 181 14 [1,3,13,0,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step82679 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82680 : Forces 17 181 15 [1,3,14,13,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82681 : Forces 17 181 15 [1,3,0,13,14,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82682 : Forces 17 181 15 [1,3,0,13,0,12,11,8,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82683 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step82684 : Forces 17 181 15 [1,3,0,13,0,12,11,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step66825 : Forces 17 181 14 [1,3,0,13,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82680⟩, True.intro⟩, step82681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82682⟩, True.intro⟩, step82683⟩, True.intro⟩, step82684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82685 : Forces 17 181 15 [1,3,0,0,13,12,11,8,0,6,0,9,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step82686 : Forces 17 181 15 [1,3,14,0,13,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step82687 : Forces 17 181 15 [1,3,0,14,13,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82688 : Forces 17 181 15 [1,3,0,0,13,12,11,8,14,6,0,9,0,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step82689 : Forces 17 181 15 [1,3,0,0,13,12,11,8,0,6,14,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step82690 : Forces 17 181 15 [1,3,0,0,13,12,11,8,0,6,0,9,14,10,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step66826 : Forces 17 181 14 [1,3,0,0,13,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step82685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82686⟩, step82687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82688⟩, True.intro⟩, step82689⟩, True.intro⟩, step82690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66827 : Forces 17 181 14 [1,3,0,0,0,12,11,8,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step66828 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step66829 : Forces 17 181 14 [1,3,0,0,0,12,11,8,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step46246 : Forces 17 181 13 [1,3,0,0,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step66823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66824⟩, step66825⟩, step66826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66827⟩, True.intro⟩, step66828⟩, True.intro⟩, step66829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46247 : Forces 17 181 13 [1,3,0,0,0,0,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 34 [(1,p 0x42835884d5a862d2316816b3954cf34618830c2),(1,p 0x2141ac3a6ad4316916b41344f34518828c2),(2,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step46248 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 9997 [(526,p 0x42835841ab20d51b31281893974d13c618830c2),(1053,p 0x35ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step46249 : Forces 17 181 13 [1,3,0,0,0,0,11,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step25012 : Forces 17 181 12 [1,3,0,0,0,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step46242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46243⟩, step46244⟩, step46245⟩, step46246⟩, True.intro⟩, True.intro⟩, step46247⟩, True.intro⟩, step46248⟩, True.intro⟩, step46249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25013 : Forces 17 181 12 [1,3,0,0,0,0,0,8,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 8 10 13 16 17 ?_
  decide +kernel

theorem step25014 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 9 11 13 16 17 ?_
  decide +kernel

theorem step25015 : Forces 17 181 12 [1,3,0,0,0,0,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10202 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step25007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25008⟩, step25009⟩, step25010⟩, step25011⟩, step25012⟩, True.intro⟩, step25013⟩, True.intro⟩, step25014⟩, True.intro⟩, step25015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3638 : Forces 17 181 10 [1,3,0,0,0,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(26,p 0x42839a861416a3662505d75513c718838c2),(53,p 0x42839a861416a3662505d75513c618830c2),(27,p 0x42839a861416a3662505d74d13c618830c2),(53,p 0x42839a861416a3662505d74d134618830c2),(476,p 0x42839a85b356a2e5a5055344d2c518828c2),(238,p 0x42839a7db356a2e5a5055144d2c518828c2),(238,p 0x42839a6d9316a2e52504513cb24418820c2),(79,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step10203 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a3262505d54cf34618830c2),(4,p 0x21861356a325a505d544f34618830c2),(12,p 0x2185d356a325a5055344f34518828c2),(8,p 0x216d9316a2e52504d13cb24418820c2),(4,p 0x6d964b5a8525244f3491c318818c2),(2,p 0x1b64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step10204 : Forces 17 181 11 [1,3,10,0,0,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 15 14 ?_
  decide +kernel

theorem step25016 : Forces 17 181 12 [1,3,0,10,0,0,0,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282eaa6394834618830c2),(4,p 0x10c309ab5192d282eaa2394834618830c2),(12,p 0x10c2e9ab5192d282a9a2394834518828c2),(8,p 0x10b6c98b51729282689e294824418820c2),(4,p 0xdb2c96b50a4a489e314a1c318818c2),(2,p 0x36c96b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step25017 : Forces 17 181 12 [1,3,11,10,0,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step25018 : Forces 17 181 12 [1,3,0,10,11,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(226,p 0x86184e5a8c989417548314418834618830c2),(503,p 0x86174d5a8c9694154c8314398834518828c2),(75,p 0x85b64c5a8c96941544831439882c518828c2),(75,p 0x85b64c5a8b96941544831439882c518828c2),(76,p 0x85b64c5a8b96941544731431882c518828c2),(25,p 0x85b64c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step25019 : Forces 17 181 12 [1,3,0,10,0,11,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 164 [(5,p 0x86184e5a8c98941728e622414834618830c2),(1,p 0x86174d5a8c96941528e622414834618830c2),(2,p 0x86174d5a8c96941524e622394834518828c2),(1,p 0x85d64c5a8b94941320e61e314824418820c2),(8,p 0x85b64c5a8b94941320e61e314824418820c2),(1,p 0x85b64c5a8b94941120e61e314824418820c2),(1,p 0x85b64c5a8b94941120e61a314824418820c2),(1,p 0x85b64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step46250 : Forces 17 181 13 [1,3,0,10,0,0,11,8,0,6,0,0,0,9,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49caa6394834618830c2),(4,p 0x86184d5a8c96940b49caa2394834618830c2),(12,p 0x86174d5a8c96940a49c9a2394834518828c2),(8,p 0x85b64c5a8b94940949c89e294824418820c2),(4,p 0x36cb25ad429291e314a1c318818c2),(2,p 0xdb25ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step46251 : Forces 17 181 13 [1,3,12,10,0,0,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step46252 : Forces 17 181 13 [1,3,0,10,12,0,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 51 [(1,p 0x430c272d464c4a05a4e54831441883c618830c2),(2,p 0x430ba6ad464b4a05a4e4c8314418834518828c2),(1,p 0x430b662d464b4a0524e44831439882c518828c2),(1,p 0x42eb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step46253 : Forces 17 181 13 [1,3,0,10,0,12,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x430c272d464c4a05a4e292622414834618830c2),(186,p 0x430ba6ad464c4a05a4e292622414834618830c2),(277,p 0x216d9316a2a525025271e314824418820c2),(278,p 0x216d9316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step46254 : Forces 17 181 13 [1,3,0,10,0,0,11,8,12,6,0,0,0,9,5,2] [] Required := by
  refine priced 10001 [(181,p 0x430c272d4316918b40b59caa6414834618830c2),(124,p 0x430c26ad4316918b40b59caa6394834618830c2),(181,p 0x430c26ad4316918b40b59caa2394834618830c2),(22,p 0x2185b316a16b48b5a09a2314834518828c2),(195,p 0x2185b316a16b48b5a09a231482c518828c2),(22,p 0x2175b316a16b48b5a08a231482c518828c2),(123,p 0x10b6c98b50b5a489e294824418820c2),(124,p 0x85b64c5a889a294824418820c2),(7,p 0x1d6592d6a22314a24318818c2),(65,p 0x1b6572d6a1a294a1c318818c2),(80,p 0x6d92d6b1a294a1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step46255 : Forces 17 181 13 [1,3,0,10,0,0,11,8,0,6,12,0,0,9,5,2] [] Required := by
  refine priced 10002 [(167,p 0x430a0c58f628c98940b49caa2414834618830c2),(333,p 0x430a0c58e628c98940b49caa2414834618830c2),(167,p 0x42e98c58c628b96940a49c89e31482c518828c2),(166,p 0x42d98c58c628b94940949c89e314824418820c2),(167,p 0x42d98c58c628b94940949c89e294824418820c2),(167,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step46256 : Forces 17 181 13 [1,3,0,10,0,0,11,8,0,6,0,12,0,9,5,2] [] Required := by
  refine priced 10000 [(370,p 0x42835884e5a8c98940b49caa2414834618830c2),(371,p 0x4283586cc5a8c96940a49c9a239482c518828c2),(185,p 0x2135ac3262d454a4a089a294824418820c2),(185,p 0x1d35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step46257 : Forces 17 181 13 [1,3,0,10,0,0,11,8,0,6,0,0,12,9,5,2] [] Required := by
  refine priced 10000 [(48,p 0x218505a8c98940b49caa6414834618830c2),(96,p 0x218505a8c96940b49caa2414834618830c2),(48,p 0x2184d5a8c96940b49caa2414834618830c2),(48,p 0x2174d5a8c96940a49c9a2414834518828c2),(337,p 0x2174d5a8c96940a49c9a2394834518828c2),(96,p 0x216cd5a8b96940a49c9a2394834518828c2),(481,p 0x1b64c5a8b94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step25020 : Forces 17 181 12 [1,3,0,10,0,0,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step46250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46251⟩, True.intro⟩, step46252⟩, step46253⟩, True.intro⟩, True.intro⟩, step46254⟩, True.intro⟩, step46255⟩, step46256⟩, step46257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25021 : Forces 17 181 12 [1,3,0,10,0,0,0,8,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 10005 [(101,p 0x86184d5a862d231682eaa6414834618830c2),(75,p 0x86174d5a862d231682eaa6414834618830c2),(100,p 0x86174d5a862d231682eaa6394834618830c2),(101,p 0x86174d5a862d231682a9a2394834518828c2),(50,p 0x8616cd5a862d231682a9a2394834518828c2),(101,p 0x8616cd5a862d22d682a9a2394834518828c2),(25,p 0x8616cc5a862d22d682a9a2394834518828c2),(151,p 0x8616cc5a862d22d682a99e31482c518828c2),(427,p 0x85d64c5a85ad22d682689a314824418820c2)] ?_
  decide +kernel

theorem step25022 : Forces 17 181 12 [1,3,0,10,0,0,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(467,p 0x861418b1cc51931282eaa2414834618830c2),(66,p 0x861358b1ac5192d282a9a239482c518828c2),(134,p 0x85d318b18c51729282689e31482c518828c2),(400,p 0x85b318b18c51729282689a314824418820c2),(66,p 0x631825292269629481c318818c2)] ?_
  decide +kernel

theorem step25023 : Forces 17 181 12 [1,3,0,10,0,0,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(264,p 0x8506b109cb51931282eaa2414834618830c2),(75,p 0x8506b0e9ab51931282eaa2414834618830c2),(395,p 0x8506b0d9ab5192d282a9a239482c518828c2),(57,p 0x84d6b0c98b51529282689a314824418820c2),(56,p 0x84d6b0c98b51529282289a314824418820c2),(57,p 0x84d6b0c98b51529282289a294824418820c2),(226,p 0x74d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step25024 : Forces 17 181 12 [1,3,0,10,0,0,0,8,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 10000 [(76,p 0x4309eb51931282eaa6414834618830c2),(76,p 0x4309eb5192d282eaa2414834618830c2),(76,p 0x4309ab5192d282eaa2394834618830c2),(418,p 0x42e9ab5192d282a9a2394834518828c2),(38,p 0x42d9ab5172d282a8a239482c518828c2),(114,p 0x36c98b51729282689e314824418820c2),(229,p 0x36c98b51729282689e294824418820c2),(114,p 0x36c96b51729282289a294824418820c2)] ?_
  decide +kernel

theorem step10205 : Forces 17 181 11 [1,3,0,10,0,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step25016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25017⟩, True.intro⟩, step25018⟩, step25019⟩, step25020⟩, True.intro⟩, step25021⟩, True.intro⟩, step25022⟩, step25023⟩, step25024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
