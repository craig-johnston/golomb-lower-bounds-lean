import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47362 : Forces 17 181 13 [1,3,0,0,0,9,0,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47363 : Forces 17 181 13 [1,3,12,0,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83452 : Forces 17 181 15 [1,3,0,12,0,9,0,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step83453 : Forces 17 181 15 [1,3,14,12,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step83454 : Forces 17 181 15 [1,3,0,12,14,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131301 : Forces 17 181 17 [1,3,0,12,0,9,14,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131302 : Forces 17 181 17 [1,3,16,12,0,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x7cd6b0c98b51529281e3148),(1,p 0x7cd6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step131303 : Forces 17 181 17 [1,3,0,12,16,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step157182 : Forces 17 181 18 [1,3,0,12,0,9,14,11,16,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157183 : Forces 17 181 18 [1,3,17,12,0,9,14,11,16,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step157184 : Forces 17 181 18 [1,3,0,12,17,9,14,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step157185 : Forces 17 181 18 [1,3,0,12,0,9,14,11,16,6,17,10,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step157186 : Forces 17 181 18 [1,3,0,12,0,9,14,11,16,6,0,10,17,8,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step131304 : Forces 17 181 17 [1,3,0,12,0,9,14,11,16,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157183⟩, True.intro⟩, step157184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157185⟩, True.intro⟩, step157186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157187 : Forces 17 181 18 [1,3,0,12,0,9,14,11,0,6,16,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157188 : Forces 17 181 18 [1,3,17,12,0,9,14,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step157189 : Forces 17 181 18 [1,3,0,12,17,9,14,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157190 : Forces 17 181 18 [1,3,0,12,0,9,14,11,17,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157191 : Forces 17 181 18 [1,3,0,12,0,9,14,11,0,6,16,10,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step131305 : Forces 17 181 17 [1,3,0,12,0,9,14,11,0,6,16,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157188⟩, True.intro⟩, step157189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131306 : Forces 17 181 17 [1,3,0,12,0,9,14,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104291 : Forces 17 181 16 [1,3,0,12,0,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131302⟩, True.intro⟩, step131303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131304⟩, True.intro⟩, step131305⟩, True.intro⟩, step131306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83455 : Forces 17 181 15 [1,3,0,12,0,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104291
  decide +kernel

theorem step83456 : Forces 17 181 15 [1,3,0,12,0,9,0,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(288,p 0x2141ac4272d4316918b41728e626414834618830c2),(225,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(192,p 0x109cd619316a16b49520e61e314824418820c2),(96,p 0x109cd619316a16b49320e61a314824418820c2),(257,p 0x109ad619316a16b49320e61a314824418820c2),(96,p 0x109ad619316a16b49120e61a314824418820c2)] ?_
  decide +kernel

theorem step83457 : Forces 17 181 15 [1,3,0,12,0,9,0,11,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step83458 : Forces 17 181 15 [1,3,0,12,0,9,0,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67827 : Forces 17 181 14 [1,3,0,12,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83453⟩, True.intro⟩, step83454⟩, True.intro⟩, step83455⟩, True.intro⟩, step83456⟩, True.intro⟩, step83457⟩, True.intro⟩, step83458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47364 : Forces 17 181 13 [1,3,0,12,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67827
  decide +kernel

theorem step83459 : Forces 17 181 15 [1,3,0,0,12,9,0,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step83460 : Forces 17 181 15 [1,3,14,0,12,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step83461 : Forces 17 181 15 [1,3,0,14,12,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131307 : Forces 17 181 17 [1,3,0,0,12,9,14,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157192 : Forces 17 181 18 [1,3,16,0,12,9,14,11,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157193 : Forces 17 181 18 [1,3,16,17,12,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(417,p 0x8506b109ab519312816938a4984a4a),(416,p 0x42835874d5a8c96940a49c4a4c)] ?_
  decide +kernel

theorem step157194 : Forces 17 181 18 [1,3,16,0,12,9,14,11,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157195 : Forces 17 181 18 [1,3,16,0,12,9,14,11,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157196 : Forces 17 181 18 [1,3,16,0,12,9,14,11,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 6 8 12 14 25 ?_
  decide +kernel

theorem step131308 : Forces 17 181 17 [1,3,16,0,12,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157194⟩, True.intro⟩, step157195⟩, True.intro⟩, step157196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131309 : Forces 17 181 17 [1,3,0,16,12,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(333,p 0x8506b109eb519312816938a498524a3c718838c2),(167,p 0x8506b109ab519312816938a4984a4a34618830c2),(167,p 0x42835874d5a8c96940a49c524c34618830c2),(166,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step131310 : Forces 17 181 17 [1,3,0,0,12,9,14,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 10005 [(326,p 0x42835884f5a862d2316816b39134618830c2),(109,p 0x42835874d5a862d2316816b39134618830c2),(435,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step131311 : Forces 17 181 17 [1,3,0,0,12,9,14,11,0,6,16,10,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x10a0d6106ac83546cc4a05a4e29261492913c718838c2),(290,p 0x10a0d6106ac835464c4a05a4e29261492913c718838c2),(145,p 0x10a0d6106ac835464c4a05a4e292614929134618830c2),(579,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step131312 : Forces 17 181 17 [1,3,0,0,12,9,14,11,0,6,0,10,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step104292 : Forces 17 181 16 [1,3,0,0,12,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131308⟩, step131309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131310⟩, True.intro⟩, step131311⟩, True.intro⟩, step131312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83462 : Forces 17 181 15 [1,3,0,0,12,9,14,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104292
  decide +kernel

theorem step83463 : Forces 17 181 15 [1,3,0,0,12,9,0,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(290,p 0x2141ac4272d4316918b41728e614729134618830c2),(193,p 0x2141ac4272d4316918b41528e612728f34618830c2),(97,p 0x2141ac3a6ad4316916b41528e612728f34618830c2),(193,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(435,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step83464 : Forces 17 181 15 [1,3,0,0,12,9,0,11,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 9998 [(82,p 0x2141ac20d5906a8d98941728e61472913c718838c2),(81,p 0x2141ac20d5906a8c98941728e61472913c718838c2),(55,p 0x2141ac20d5906a8c98941728e612729134618830c2),(27,p 0x2141ac20d5906a8c98941728e612728f34618830c2),(381,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(54,p 0x2141ac1cd58d6a8c96941524e610728f34618830c2),(449,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step83465 : Forces 17 181 15 [1,3,0,0,12,9,0,11,0,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67828 : Forces 17 181 14 [1,3,0,0,12,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83460⟩, step83461⟩, True.intro⟩, True.intro⟩, step83462⟩, True.intro⟩, step83463⟩, True.intro⟩, step83464⟩, True.intro⟩, step83465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47365 : Forces 17 181 13 [1,3,0,0,12,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67828
  decide +kernel

theorem step83466 : Forces 17 181 15 [1,3,0,0,0,9,12,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step83467 : Forces 17 181 15 [1,3,14,0,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131313 : Forces 17 181 17 [1,3,0,14,0,9,12,11,0,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157197 : Forces 17 181 18 [1,3,16,14,0,9,12,11,0,6,0,10,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step157198 : Forces 17 181 18 [1,3,16,14,17,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x109ad619316a2a5250),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step157199 : Forces 17 181 18 [1,3,16,14,0,9,12,11,17,6,0,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step157200 : Forces 17 181 18 [1,3,16,14,0,9,12,11,0,6,17,10,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step157201 : Forces 17 181 18 [1,3,16,14,0,9,12,11,0,6,0,10,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step131314 : Forces 17 181 17 [1,3,16,14,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step157197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157199⟩, True.intro⟩, step157200⟩, True.intro⟩, step157201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131315 : Forces 17 181 17 [1,3,0,14,16,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(333,p 0x8506b109eb519312816938a498524a3c718838c2),(167,p 0x8506b109ab519312816938a4984a4a34618830c2),(167,p 0x42835874d5a8c96940a49c524c34618830c2),(166,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step131316 : Forces 17 181 17 [1,3,0,14,0,9,12,11,16,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(230,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(57,p 0x4283586cd5a862d22d6822394834618830c2),(633,p 0x2139ac3262d42d691e314824418820c2),(344,p 0x2135ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step131317 : Forces 17 181 17 [1,3,0,14,0,9,12,11,0,6,16,10,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step131318 : Forces 17 181 17 [1,3,0,14,0,9,12,11,0,6,0,10,16,8,5,2] [] Required := by
  refine priced 9997 [(1,p 0x427ad464c4a0624e29262641483c718838c2),(51,p 0x427ad464c4a05a4e29262641483c618830c2),(22,p 0x427ad464c4a05a4e29262241483c618830c2),(1,p 0x426ad464c4a05a4e29262241483c618830c2),(23,p 0x426ad464c4a05a4e292622414834618830c2),(52,p 0x426ad464c4a05a4e292622394834618830c2),(267,p 0x426ad464b4a05a4e292622394834618830c2),(23,p 0x3a6ad464b4a0524e292622394834618830c2),(165,p 0x3a6ad464b4a0524e252622394834518828c2),(1,p 0x3a62d464b4a0524e252622394834518828c2),(22,p 0x3662d464b4a0524e252622394834518828c2),(73,p 0x3662d464a4a0524e25261e39482c518828c2),(13,p 0x19316a32525025271e29482c518828c2),(286,p 0x19316a2e525025271e294824418820c2),(13,p 0x19316a2e4a50252716294824418820c2),(32,p 0x19316a2a4a50252716294824418820c2)] ?_
  decide +kernel

theorem step104293 : Forces 17 181 16 [1,3,0,14,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131314⟩, True.intro⟩, step131315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131316⟩, True.intro⟩, step131317⟩, True.intro⟩, step131318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83468 : Forces 17 181 15 [1,3,0,14,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104293
  decide +kernel

theorem step83469 : Forces 17 181 15 [1,3,0,0,14,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step83470 : Forces 17 181 15 [1,3,0,0,0,9,12,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step83471 : Forces 17 181 15 [1,3,0,0,0,9,12,11,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10005 [(155,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(388,p 0x2141ac20d5906a8c98940b49c524c45134618830c2),(1085,p 0xd6b452523491c318818c2),(77,p 0xd6b452522c91c318818c2),(1241,p 0x2108)] ?_
  decide +kernel

theorem step83472 : Forces 17 181 15 [1,3,0,0,0,9,12,11,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 11 14 32 ?_
  decide +kernel

theorem step67829 : Forces 17 181 14 [1,3,0,0,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83467⟩, step83468⟩, step83469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83470⟩, True.intro⟩, step83471⟩, True.intro⟩, step83472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47366 : Forces 17 181 13 [1,3,0,0,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67829
  decide +kernel

theorem step47367 : Forces 17 181 13 [1,3,0,0,0,9,0,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(317,p 0x42835874d5a862d231682a51cc44f34618830c2),(635,p 0x4283586cd5a862d231682a51cc44d2c518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step47368 : Forces 17 181 13 [1,3,0,0,0,9,0,11,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10001 [(336,p 0x42835841ab20d51b31283259cc4d13c618830c2),(268,p 0x42835841ab20d51931282e51cc45134618830c2),(805,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47369 : Forces 17 181 13 [1,3,0,0,0,9,0,11,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25633 : Forces 17 181 12 [1,3,0,0,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47363⟩, step47364⟩, step47365⟩, True.intro⟩, step47366⟩, True.intro⟩, step47367⟩, True.intro⟩, step47368⟩, True.intro⟩, step47369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47370 : Forces 17 181 13 [1,3,0,0,0,9,0,0,11,6,0,10,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step47371 : Forces 17 181 13 [1,3,12,0,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step83473 : Forces 17 181 15 [1,3,0,12,0,9,0,0,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step83474 : Forces 17 181 15 [1,3,14,12,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step83475 : Forces 17 181 15 [1,3,0,12,14,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(28,p 0x2141ac4282d4396932c96730a39449c83c718838c2),(86,p 0x2141ac4282d4356932c96730a39449c83c718838c2),(28,p 0x2141ac4282d4356932b94730a39441c83c718838c2),(285,p 0x2141ac4272d4316932a94730839439c834618830c2),(114,p 0x2141ac3a6ad431692ea94730839439c834618830c2),(143,p 0x2141ac3662d431692ea94730839439c834618830c2),(114,p 0x2141ac3662d431692ea92730839439c834618830c2)] ?_
  decide +kernel

theorem step131319 : Forces 17 181 17 [1,3,0,12,0,9,14,0,11,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131320 : Forces 17 181 17 [1,3,16,12,0,9,14,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step131321 : Forces 17 181 17 [1,3,0,12,16,9,14,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 101 [(2,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(4,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(2,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(1,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step131322 : Forces 17 181 17 [1,3,0,12,0,9,14,16,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(51,p 0x10a0d621416a1cb48c5a062ce2d662a41483c718838c2),(308,p 0x42835874d5a862d2316822394834618830c2),(154,p 0x42835874d5a862d22d6822394834518828c2),(666,p 0x2139ac3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step131323 : Forces 17 181 17 [1,3,0,12,0,9,14,0,11,6,16,10,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac83543da932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(196,p 0x1ad688420294a1c318818c2),(393,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131324 : Forces 17 181 17 [1,3,0,12,0,9,14,0,11,6,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104294 : Forces 17 181 16 [1,3,0,12,0,9,14,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131320⟩, True.intro⟩, step131321⟩, True.intro⟩, True.intro⟩, step131322⟩, True.intro⟩, True.intro⟩, step131323⟩, True.intro⟩, step131324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83476 : Forces 17 181 15 [1,3,0,12,0,9,14,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104294
  decide +kernel

theorem step83477 : Forces 17 181 15 [1,3,0,12,0,9,0,14,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(250,p 0x2141ac4272d4316918b41728e622394834618830c2),(417,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(250,p 0x109cd619316a16b49320e61a314824418820c2),(83,p 0x109ad619316a16b49120e61a314824418820c2),(833,p 0x39ce)] ?_
  decide +kernel

theorem step83478 : Forces 17 181 15 [1,3,0,12,0,9,0,0,11,6,14,10,0,8,5,2] [] Required := by
  refine priced 9997 [(217,p 0x2141ac20d5906a873526592ce62641483c718838c2),(435,p 0x10a0d6106ac735465728e622394834618830c2),(435,p 0x44739c294a1c318818c2),(217,p 0x44739c18c6)] ?_
  decide +kernel

theorem step83479 : Forces 17 181 15 [1,3,0,12,0,9,0,0,11,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step67830 : Forces 17 181 14 [1,3,0,12,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83474⟩, True.intro⟩, step83475⟩, True.intro⟩, step83476⟩, step83477⟩, True.intro⟩, True.intro⟩, step83478⟩, True.intro⟩, step83479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47372 : Forces 17 181 13 [1,3,0,12,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67830
  decide +kernel

theorem step47373 : Forces 17 181 13 [1,3,0,0,12,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9998 [(67,p 0x4283588505a872d265928e61472913c718838c2),(252,p 0x42835884e5a86ad265528e612728f34618830c2),(285,p 0x42835874d5a862d265528e612728f34618830c2),(134,p 0x42835874d5a862d25d528e610728f34518828c2),(403,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step83480 : Forces 17 181 15 [1,3,0,0,0,9,12,0,11,6,0,10,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step83481 : Forces 17 181 15 [1,3,14,0,0,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step131325 : Forces 17 181 17 [1,3,0,14,0,9,12,0,11,6,0,10,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131326 : Forces 17 181 17 [1,3,16,14,0,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step131327 : Forces 17 181 17 [1,3,0,14,16,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x10a0d621416a1cb499310716830a41442083c718838c2),(3,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step131328 : Forces 17 181 17 [1,3,0,14,0,9,12,16,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(51,p 0x10a0d621416a1cb48c5a062ce2d662a41483c718838c2),(308,p 0x42835874d5a862d2316822394834618830c2),(154,p 0x42835874d5a862d22d6822394834518828c2),(666,p 0x2139ac3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step131329 : Forces 17 181 17 [1,3,0,14,0,9,12,0,11,6,16,10,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac83543da932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(196,p 0x1ad688420294a1c318818c2),(393,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131330 : Forces 17 181 17 [1,3,0,14,0,9,12,0,11,6,0,10,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104295 : Forces 17 181 16 [1,3,0,14,0,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step131325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131326⟩, True.intro⟩, step131327⟩, True.intro⟩, True.intro⟩, step131328⟩, True.intro⟩, True.intro⟩, step131329⟩, True.intro⟩, step131330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83482 : Forces 17 181 15 [1,3,0,14,0,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104295
  decide +kernel

theorem step83483 : Forces 17 181 15 [1,3,0,0,14,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(256,p 0x2141ac4282d4396932620e29061482913c718838c2),(129,p 0x2141ac3a6ad431692e520e250610828f2c518828c2),(384,p 0x2141ac3662d431692e520e250610828f2c518828c2),(513,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step83484 : Forces 17 181 15 [1,3,0,0,0,9,12,14,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step83485 : Forces 17 181 15 [1,3,0,0,0,9,12,0,11,6,14,10,0,8,5,2] [] Required := by
  refine priced 10007 [(417,p 0x2141ac20d5906a883526cc41c620c5513c718838c2),(416,p 0x35ad22420e3491c318818c2),(834,p 0xd6b442102c91c318818c2),(1666,p 0x2108)] ?_
  decide +kernel

theorem step83486 : Forces 17 181 15 [1,3,0,0,0,9,12,0,11,6,0,10,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step67831 : Forces 17 181 14 [1,3,0,0,0,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step83480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83481⟩, step83482⟩, step83483⟩, True.intro⟩, True.intro⟩, step83484⟩, True.intro⟩, True.intro⟩, step83485⟩, True.intro⟩, step83486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47374 : Forces 17 181 13 [1,3,0,0,0,9,12,0,11,6,0,10,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67831
  decide +kernel

theorem step47375 : Forces 17 181 13 [1,3,0,0,0,9,0,12,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9996 [(317,p 0x42835874d5a862d231682a51cc44f34618830c2),(635,p 0x4283586cd5a862d231682a51cc44d2c518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step47376 : Forces 17 181 13 [1,3,0,0,0,9,0,0,11,6,12,10,0,8,5,2] [] Required := by
  refine priced 9999 [(192,p 0x42835841ab20d5106a4db261cc4d13c618830c2),(385,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(577,p 0xd6b489e39cc2c91c318818c2),(384,p 0x35ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step47377 : Forces 17 181 13 [1,3,0,0,0,9,0,0,11,6,0,10,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step25634 : Forces 17 181 12 [1,3,0,0,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step47370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47371⟩, step47372⟩, step47373⟩, True.intro⟩, step47374⟩, step47375⟩, True.intro⟩, True.intro⟩, step47376⟩, True.intro⟩, step47377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25635 : Forces 17 181 12 [1,3,0,0,0,9,0,0,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 10001 [(27,p 0x8506b0835641aa42db261cc5513c718838c2),(534,p 0x8506b0835641aa32cae51cc45134618830c2),(520,p 0x35ad2a9a239cc34b24318818c2),(54,p 0x35ad2a8a239cc3491c318818c2),(315,p 0x35ad2a89e39cc2c91c318818c2),(137,p 0x12948739c2108)] ?_
  decide +kernel

theorem step25636 : Forces 17 181 12 [1,3,0,0,0,9,0,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10402 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861416a36bae51cc4d134618830c2),(741,p 0x7592d6a2eaa241cc3cd24418820c2),(370,p 0x6d72d6a2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step10403 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32c9683954cf34618830c2),(4,p 0x21861356a32b96839544f34618830c2),(12,p 0x2185d356a32b94839344f34518828c2),(8,p 0x216d9316a2ea9283913cb24418820c2),(4,p 0x1b6592d6a2a890838f3491c318818c2),(2,p 0x1b64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step10404 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

end Pure17L181
