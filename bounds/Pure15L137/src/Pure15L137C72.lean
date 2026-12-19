import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4546 : Forces 15 137 11 [1,3,0,6,0,0,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a9a2394834518828c2),(2,p 0x3ae96b51729282689e314824418820c2),(2,p 0x3a5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4547 : Forces 15 137 11 [1,3,10,6,0,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c9694154d11ca40c51852882942),(2,p 0x3ae96b51729282689e3148),(2,p 0x3a5ad65494a089e314a)] ?_
  decide +kernel

theorem step4548 : Forces 15 137 11 [1,3,0,6,10,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(69,p 0x1d74e5a8c9694154c8314418834618830c2),(105,p 0x1d74e5a8c9694154c8314418834518828c2),(555,p 0x1d74e5a8c9694154c8314398834518828c2),(70,p 0x1d74e5a8b9694154c8314398834518828c2),(173,p 0x1d74c5a8b9494154c831439882c518828c2),(35,p 0x1d5cb5a8a9494113c631431882c518828c2)] ?_
  decide +kernel

theorem step9980 : Forces 15 137 12 [1,3,0,6,0,10,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9981 : Forces 15 137 12 [1,3,11,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0xeba72d464b4a0a9273111ca40c51852882942),(270,p 0x7592d6a2a5250448398314a),(270,p 0x1d2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step9982 : Forces 15 137 12 [1,3,0,6,11,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step19066 : Forces 15 137 13 [1,3,0,6,0,10,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step19067 : Forces 15 137 13 [1,3,12,6,0,10,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step19068 : Forces 15 137 13 [1,3,0,6,12,10,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c96940a49c4a4c34518828c2),(434,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step19069 : Forces 15 137 13 [1,3,0,6,0,10,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19070 : Forces 15 137 13 [1,3,0,6,0,10,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step29602 : Forces 15 137 14 [1,3,0,6,0,10,11,9,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29603 : Forces 15 137 14 [1,3,13,6,0,10,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29604 : Forces 15 137 14 [1,3,0,6,13,10,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step29605 : Forces 15 137 14 [1,3,0,6,0,10,11,9,13,8,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29606 : Forces 15 137 14 [1,3,0,6,0,10,11,9,0,8,13,12,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step19071 : Forces 15 137 13 [1,3,0,6,0,10,11,9,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step29602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29603⟩, True.intro⟩, step29604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29605⟩, True.intro⟩, step29606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9983 : Forces 15 137 12 [1,3,0,6,0,10,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19067⟩, True.intro⟩, step19068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19069⟩, True.intro⟩, step19070⟩, step19071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19072 : Forces 15 137 13 [1,3,0,6,0,10,0,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step19073 : Forces 15 137 13 [1,3,12,6,0,10,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step19074 : Forces 15 137 13 [1,3,0,6,12,10,0,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step19075 : Forces 15 137 13 [1,3,0,6,0,10,12,9,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step19076 : Forces 15 137 13 [1,3,0,6,0,10,0,9,11,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step19077 : Forces 15 137 13 [1,3,0,6,0,10,0,9,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step9984 : Forces 15 137 12 [1,3,0,6,0,10,0,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19073⟩, True.intro⟩, step19074⟩, True.intro⟩, step19075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19076⟩, step19077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9985 : Forces 15 137 12 [1,3,0,6,0,10,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0x74e62cb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step19078 : Forces 15 137 13 [1,3,0,6,0,10,0,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19079 : Forces 15 137 13 [1,3,12,6,0,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step19080 : Forces 15 137 13 [1,3,0,6,12,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29607 : Forces 15 137 14 [1,3,0,6,0,10,12,9,0,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29608 : Forces 15 137 14 [1,3,13,6,0,10,12,9,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29609 : Forces 15 137 14 [1,3,0,6,13,10,12,9,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step29610 : Forces 15 137 14 [1,3,0,6,0,10,12,9,13,8,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29611 : Forces 15 137 14 [1,3,0,6,0,10,12,9,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step19081 : Forces 15 137 13 [1,3,0,6,0,10,12,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29608⟩, True.intro⟩, step29609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29610⟩, True.intro⟩, step29611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29612 : Forces 15 137 14 [1,3,0,6,0,10,0,9,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29613 : Forces 15 137 14 [1,3,13,6,0,10,0,9,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29614 : Forces 15 137 14 [1,3,0,6,13,10,0,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step35802 : Forces 15 137 15 [1,3,0,6,0,10,13,9,12,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35803 : Forces 15 137 15 [1,3,14,6,0,10,13,9,12,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35804 : Forces 15 137 15 [1,3,0,6,14,10,13,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35805 : Forces 15 137 15 [1,3,0,6,0,10,13,9,12,8,14,11,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step29615 : Forces 15 137 14 [1,3,0,6,0,10,13,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step35802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35803⟩, True.intro⟩, step35804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29616 : Forces 15 137 14 [1,3,0,6,0,10,0,9,12,8,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step19082 : Forces 15 137 13 [1,3,0,6,0,10,0,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29613⟩, True.intro⟩, step29614⟩, True.intro⟩, step29615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19083 : Forces 15 137 13 [1,3,0,6,0,10,0,9,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9986 : Forces 15 137 12 [1,3,0,6,0,10,0,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19079⟩, True.intro⟩, step19080⟩, True.intro⟩, step19081⟩, True.intro⟩, step19082⟩, True.intro⟩, step19083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4549 : Forces 15 137 11 [1,3,0,6,0,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9981⟩, True.intro⟩, step9982⟩, True.intro⟩, step9983⟩, True.intro⟩, step9984⟩, True.intro⟩, step9985⟩, step9986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4550 : Forces 15 137 11 [1,3,0,6,0,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(3,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0x18c6094a4318c),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step9987 : Forces 15 137 12 [1,3,0,6,0,0,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step9988 : Forces 15 137 12 [1,3,11,6,0,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b4154d11ca40c51852882942),(2,p 0xeba5ad42d692689e3148),(2,p 0x74b5ac89e314a)] ?_
  decide +kernel

theorem step9989 : Forces 15 137 12 [1,3,0,6,11,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 9999 [(46,p 0xeba72d4316916b415549314418834618830c2),(780,p 0xeba72d4316916b4154c8314398834518828c2),(91,p 0x75d316a16b4954c831439882c518828c2),(138,p 0x3ab96b513446314318824418820c2)] ?_
  decide +kernel

theorem step19084 : Forces 15 137 13 [1,3,0,6,0,11,0,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step19085 : Forces 15 137 13 [1,3,12,6,0,11,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step19086 : Forces 15 137 13 [1,3,0,6,12,11,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19087 : Forces 15 137 13 [1,3,0,6,0,11,12,9,10,8,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step19088 : Forces 15 137 13 [1,3,0,6,0,11,0,9,10,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step19089 : Forces 15 137 13 [1,3,0,6,0,11,0,9,10,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9990 : Forces 15 137 12 [1,3,0,6,0,11,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19085⟩, True.intro⟩, step19086⟩, True.intro⟩, step19087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19088⟩, step19089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9991 : Forces 15 137 12 [1,3,0,6,0,0,11,9,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(175,p 0xeba72d4396918b40b59caa6414834618830c2),(527,p 0x75d396a18b48b5a09a239482c518828c2),(526,p 0x1d64b5a889a314824418820c2)] ?_
  decide +kernel

theorem step9992 : Forces 15 137 12 [1,3,0,6,0,0,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step9993 : Forces 15 137 12 [1,3,0,6,0,0,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4551 : Forces 15 137 11 [1,3,0,6,0,0,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step9987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9988⟩, True.intro⟩, step9989⟩, step9990⟩, step9991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step9992⟩, step9993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4552 : Forces 15 137 11 [1,3,0,6,0,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5192d282a9a2394834518828c2),(1,p 0xe9cc59729282689e314824418820c2)] ?_
  decide +kernel

theorem step9994 : Forces 15 137 12 [1,3,0,6,0,0,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step9995 : Forces 15 137 12 [1,3,11,6,0,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9996 : Forces 15 137 12 [1,3,0,6,11,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step19090 : Forces 15 137 13 [1,3,0,6,0,11,0,9,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19091 : Forces 15 137 13 [1,3,12,6,0,11,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19092 : Forces 15 137 13 [1,3,0,6,12,11,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step29617 : Forces 15 137 14 [1,3,0,6,0,11,12,9,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29618 : Forces 15 137 14 [1,3,13,6,0,11,12,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29619 : Forces 15 137 14 [1,3,0,6,13,11,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step29620 : Forces 15 137 14 [1,3,0,6,0,11,12,9,13,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29621 : Forces 15 137 14 [1,3,0,6,0,11,12,9,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step19093 : Forces 15 137 13 [1,3,0,6,0,11,12,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29618⟩, True.intro⟩, step29619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29620⟩, True.intro⟩, step29621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29622 : Forces 15 137 14 [1,3,0,6,0,11,0,9,12,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29623 : Forces 15 137 14 [1,3,13,6,0,11,0,9,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29624 : Forces 15 137 14 [1,3,0,6,13,11,0,9,12,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1d396a18b48b5a0a94730839441c834618830c2),(454,p 0x1d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step35806 : Forces 15 137 15 [1,3,0,6,0,11,13,9,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35807 : Forces 15 137 15 [1,3,14,6,0,11,13,9,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35808 : Forces 15 137 15 [1,3,0,6,14,11,13,9,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35809 : Forces 15 137 15 [1,3,0,6,0,11,13,9,12,8,14,10,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step29625 : Forces 15 137 14 [1,3,0,6,0,11,13,9,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35807⟩, True.intro⟩, step35808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29626 : Forces 15 137 14 [1,3,0,6,0,11,0,9,12,8,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step19094 : Forces 15 137 13 [1,3,0,6,0,11,0,9,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29623⟩, True.intro⟩, step29624⟩, True.intro⟩, step29625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19095 : Forces 15 137 13 [1,3,0,6,0,11,0,9,0,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9997 : Forces 15 137 12 [1,3,0,6,0,11,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19091⟩, True.intro⟩, step19092⟩, True.intro⟩, step19093⟩, True.intro⟩, step19094⟩, True.intro⟩, step19095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19096 : Forces 15 137 13 [1,3,0,6,0,0,11,9,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step19097 : Forces 15 137 13 [1,3,12,6,0,0,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19098 : Forces 15 137 13 [1,3,0,6,12,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step29627 : Forces 15 137 14 [1,3,0,6,0,12,11,9,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29628 : Forces 15 137 14 [1,3,13,6,0,12,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29629 : Forces 15 137 14 [1,3,0,6,13,12,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 51 [(3,p 0x74e5a8b96940a49c524c2c518828c2),(2,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x325ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step35810 : Forces 15 137 15 [1,3,0,6,0,12,11,9,13,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35811 : Forces 15 137 15 [1,3,14,6,0,12,11,9,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35812 : Forces 15 137 15 [1,3,0,6,14,12,11,9,13,8,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step35813 : Forces 15 137 15 [1,3,0,6,0,12,11,9,13,8,14,10,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step29630 : Forces 15 137 14 [1,3,0,6,0,12,11,9,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35811⟩, True.intro⟩, step35812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29631 : Forces 15 137 14 [1,3,0,6,0,12,11,9,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step19099 : Forces 15 137 13 [1,3,0,6,0,12,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29628⟩, True.intro⟩, step29629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29630⟩, True.intro⟩, step29631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19100 : Forces 15 137 13 [1,3,0,6,0,0,11,9,12,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19101 : Forces 15 137 13 [1,3,0,6,0,0,11,9,0,8,12,10,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step9998 : Forces 15 137 12 [1,3,0,6,0,0,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19097⟩, True.intro⟩, step19098⟩, step19099⟩, True.intro⟩, True.intro⟩, step19100⟩, True.intro⟩, step19101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19102 : Forces 15 137 13 [1,3,0,6,0,0,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step19103 : Forces 15 137 13 [1,3,12,6,0,0,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19104 : Forces 15 137 13 [1,3,0,6,12,0,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 9998 [(129,p 0x3a72d4316916b415548314418834618830c2),(561,p 0x3a72d4316916b4154c8314398834518828c2),(258,p 0x1d396a16b4954c831439882c518828c2),(86,p 0xb5ac89e318a24418820c2)] ?_
  decide +kernel

theorem step29632 : Forces 15 137 14 [1,3,0,6,0,12,0,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29633 : Forces 15 137 14 [1,3,13,6,0,12,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29634 : Forces 15 137 14 [1,3,0,6,13,12,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35814 : Forces 15 137 15 [1,3,0,6,0,12,13,9,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35815 : Forces 15 137 15 [1,3,14,6,0,12,13,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35816 : Forces 15 137 15 [1,3,0,6,14,12,13,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step35817 : Forces 15 137 15 [1,3,0,6,0,12,13,9,11,8,14,10,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step29635 : Forces 15 137 14 [1,3,0,6,0,12,13,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35815⟩, True.intro⟩, step35816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29636 : Forces 15 137 14 [1,3,0,6,0,12,0,9,11,8,13,10,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step19105 : Forces 15 137 13 [1,3,0,6,0,12,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29633⟩, True.intro⟩, step29634⟩, True.intro⟩, step29635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29637 : Forces 15 137 14 [1,3,0,6,0,0,12,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29638 : Forces 15 137 14 [1,3,13,6,0,0,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29639 : Forces 15 137 14 [1,3,0,6,13,0,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35818 : Forces 15 137 15 [1,3,0,6,0,13,12,9,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35819 : Forces 15 137 15 [1,3,14,6,0,13,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35820 : Forces 15 137 15 [1,3,0,6,14,13,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step35821 : Forces 15 137 15 [1,3,0,6,0,13,12,9,11,8,14,10,5,2] [] Required := by
  refine collision 6 9 9 12 32 ?_
  decide +kernel

theorem step29640 : Forces 15 137 14 [1,3,0,6,0,13,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step35818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35819⟩, True.intro⟩, step35820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29641 : Forces 15 137 14 [1,3,0,6,0,0,12,9,11,8,13,10,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step19106 : Forces 15 137 13 [1,3,0,6,0,0,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step29637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29638⟩, True.intro⟩, step29639⟩, step29640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19107 : Forces 15 137 13 [1,3,0,6,0,0,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step9999 : Forces 15 137 12 [1,3,0,6,0,0,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19103⟩, True.intro⟩, step19104⟩, step19105⟩, step19106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10000 : Forces 15 137 12 [1,3,0,6,0,0,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4553 : Forces 15 137 11 [1,3,0,6,0,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step9994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9995⟩, True.intro⟩, step9996⟩, step9997⟩, step9998⟩, True.intro⟩, step9999⟩, True.intro⟩, step10000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2225 : Forces 15 137 10 [1,3,0,6,0,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4547⟩, True.intro⟩, step4548⟩, step4549⟩, step4550⟩, True.intro⟩, step4551⟩, True.intro⟩, step4552⟩, step4553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4554 : Forces 15 137 11 [1,3,0,6,0,0,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa9a2394834518828c2),(2,p 0x3ae96b50b5a4aa689e314824418820c2),(2,p 0x1d2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step4555 : Forces 15 137 11 [1,3,10,6,0,0,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54d11ca40c51852882942),(2,p 0x3ae96b50b5a4aa689e3148),(2,p 0x1d2d6b2689e314a)] ?_
  decide +kernel

theorem step4556 : Forces 15 137 11 [1,3,0,6,10,0,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 9996 [(121,p 0x1d74e5a86ad25d5549314418834618830c2),(727,p 0x1d74e5a862d25d54c8314398834518828c2),(182,p 0xeb25ad45533c731431882c418820c2),(243,p 0x318c2239ce)] ?_
  decide +kernel

theorem step10001 : Forces 15 137 12 [1,3,0,6,0,10,0,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step10002 : Forces 15 137 12 [1,3,11,6,0,10,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step10003 : Forces 15 137 12 [1,3,0,6,11,10,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step19108 : Forces 15 137 13 [1,3,0,6,0,10,11,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19109 : Forces 15 137 13 [1,3,12,6,0,10,11,0,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step19110 : Forces 15 137 13 [1,3,0,6,12,10,11,0,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step19111 : Forces 15 137 13 [1,3,0,6,0,10,11,12,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19112 : Forces 15 137 13 [1,3,0,6,0,10,11,0,9,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step19113 : Forces 15 137 13 [1,3,0,6,0,10,11,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10004 : Forces 15 137 12 [1,3,0,6,0,10,11,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19109⟩, True.intro⟩, step19110⟩, True.intro⟩, True.intro⟩, step19111⟩, True.intro⟩, True.intro⟩, step19112⟩, step19113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19114 : Forces 15 137 13 [1,3,0,6,0,10,0,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step19115 : Forces 15 137 13 [1,3,12,6,0,10,0,11,9,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step19116 : Forces 15 137 13 [1,3,0,6,12,10,0,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step29642 : Forces 15 137 14 [1,3,0,6,0,10,12,11,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29643 : Forces 15 137 14 [1,3,13,6,0,10,12,11,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step29644 : Forces 15 137 14 [1,3,0,6,13,10,12,11,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step29645 : Forces 15 137 14 [1,3,0,6,0,10,12,11,9,8,13,0,5,2] [] Required := by
  refine priced 9998 [(107,p 0xe9cc58e628731231882641483c618830c2),(214,p 0x74e62c731439892239483c618830c2),(107,p 0x74e62c7314398922394834618830c2),(53,p 0x74e62c731435892239482c418820c2),(695,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step29646 : Forces 15 137 14 [1,3,0,6,0,10,12,11,9,8,0,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19117 : Forces 15 137 13 [1,3,0,6,0,10,12,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step29642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29643⟩, True.intro⟩, step29644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29645⟩, step29646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19118 : Forces 15 137 13 [1,3,0,6,0,10,0,11,9,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step19119 : Forces 15 137 13 [1,3,0,6,0,10,0,11,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10005 : Forces 15 137 12 [1,3,0,6,0,10,0,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19115⟩, True.intro⟩, step19116⟩, True.intro⟩, step19117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19118⟩, step19119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10006 : Forces 15 137 12 [1,3,0,6,0,10,0,0,9,8,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125d524e622394834518828c2),(1,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step10007 : Forces 15 137 12 [1,3,0,6,0,10,0,0,9,8,0,11,5,2] [] Required := by
  refine priced 9997 [(714,p 0x74e5a872d25d528e622394834618830c2),(238,p 0x325ad45511ce61a294824418820c2),(1191,p 0x2239ce)] ?_
  decide +kernel

theorem step4557 : Forces 15 137 11 [1,3,0,6,0,10,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10002⟩, True.intro⟩, step10003⟩, True.intro⟩, step10004⟩, step10005⟩, True.intro⟩, True.intro⟩, step10006⟩, step10007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10008 : Forces 15 137 12 [1,3,0,6,0,0,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step10009 : Forces 15 137 12 [1,3,11,6,0,0,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step10010 : Forces 15 137 12 [1,3,0,6,11,0,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step19120 : Forces 15 137 13 [1,3,0,6,0,11,10,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19121 : Forces 15 137 13 [1,3,12,6,0,11,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step19122 : Forces 15 137 13 [1,3,0,6,12,11,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step19123 : Forces 15 137 13 [1,3,0,6,0,11,10,12,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19124 : Forces 15 137 13 [1,3,0,6,0,11,10,0,9,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step19125 : Forces 15 137 13 [1,3,0,6,0,11,10,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10011 : Forces 15 137 12 [1,3,0,6,0,11,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19121⟩, True.intro⟩, step19122⟩, True.intro⟩, True.intro⟩, step19123⟩, True.intro⟩, True.intro⟩, step19124⟩, step19125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19126 : Forces 15 137 13 [1,3,0,6,0,0,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a09a2394834518828c2),(2,p 0x3ae96b50b5a489e314824418820c2),(2,p 0x1d2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step19127 : Forces 15 137 13 [1,3,12,6,0,0,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step19128 : Forces 15 137 13 [1,3,0,6,12,0,10,11,9,8,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x3ae9cb50c5a45ad04c8314398834518828c2),(172,p 0x1d74c5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step19129 : Forces 15 137 13 [1,3,0,6,0,12,10,11,9,8,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step19130 : Forces 15 137 13 [1,3,0,6,0,0,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step19131 : Forces 15 137 13 [1,3,0,6,0,0,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step10012 : Forces 15 137 12 [1,3,0,6,0,0,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19127⟩, True.intro⟩, step19128⟩, step19129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19130⟩, step19131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10013 : Forces 15 137 12 [1,3,0,6,0,0,10,0,9,8,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125ca41c9a2394834518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step19132 : Forces 15 137 13 [1,3,0,6,0,0,10,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step19133 : Forces 15 137 13 [1,3,12,6,0,0,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step19134 : Forces 15 137 13 [1,3,0,6,12,0,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29647 : Forces 15 137 14 [1,3,0,6,0,12,10,0,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29648 : Forces 15 137 14 [1,3,13,6,0,12,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29649 : Forces 15 137 14 [1,3,0,6,13,12,10,0,9,8,0,11,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step29650 : Forces 15 137 14 [1,3,0,6,0,12,10,13,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step29651 : Forces 15 137 14 [1,3,0,6,0,12,10,0,9,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19135 : Forces 15 137 13 [1,3,0,6,0,12,10,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29648⟩, True.intro⟩, step29649⟩, True.intro⟩, True.intro⟩, step29650⟩, True.intro⟩, True.intro⟩, step29651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29652 : Forces 15 137 14 [1,3,0,6,0,0,10,12,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29653 : Forces 15 137 14 [1,3,13,6,0,0,10,12,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29654 : Forces 15 137 14 [1,3,0,6,13,0,10,12,9,8,0,11,5,2] [] Required := by
  refine priced 10003 [(208,p 0xe9cb50e5a45ad0549314418834618830c2),(209,p 0xe9cb50c5a45ad04c831439882c518828c2),(625,p 0x74d5a85ad24c731439882c518828c2)] ?_
  decide +kernel

theorem step35822 : Forces 15 137 15 [1,3,0,6,0,13,10,12,9,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35823 : Forces 15 137 15 [1,3,14,6,0,13,10,12,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35824 : Forces 15 137 15 [1,3,0,6,14,13,10,12,9,8,0,11,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb50e5a45ad034618830c2),(1,p 0x74d5a85ad22c518828c2)] ?_
  decide +kernel

theorem step35825 : Forces 15 137 15 [1,3,0,6,0,13,10,12,9,8,14,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step29655 : Forces 15 137 14 [1,3,0,6,0,13,10,12,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step35822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35823⟩, True.intro⟩, step35824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29656 : Forces 15 137 14 [1,3,0,6,0,0,10,12,9,8,13,11,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step19136 : Forces 15 137 13 [1,3,0,6,0,0,10,12,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29653⟩, True.intro⟩, step29654⟩, step29655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19137 : Forces 15 137 13 [1,3,0,6,0,0,10,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step10014 : Forces 15 137 12 [1,3,0,6,0,0,10,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19133⟩, True.intro⟩, step19134⟩, step19135⟩, True.intro⟩, step19136⟩, True.intro⟩, True.intro⟩, step19137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4558 : Forces 15 137 11 [1,3,0,6,0,0,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10009⟩, True.intro⟩, step10010⟩, step10011⟩, True.intro⟩, step10012⟩, True.intro⟩, True.intro⟩, step10013⟩, step10014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10015 : Forces 15 137 12 [1,3,0,6,0,0,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step10016 : Forces 15 137 12 [1,3,11,6,0,0,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step10017 : Forces 15 137 12 [1,3,0,6,11,0,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step19138 : Forces 15 137 13 [1,3,0,6,0,11,0,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step19139 : Forces 15 137 13 [1,3,12,6,0,11,0,10,9,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step19140 : Forces 15 137 13 [1,3,0,6,12,11,0,10,9,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x75d396a18b48b5a0a94730939441c834618830c2),(2,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step19141 : Forces 15 137 13 [1,3,0,6,0,11,12,10,9,8,0,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x3ae9cb50e5a45ad02d6726414834618830c2),(618,p 0x1d74e5a862d22d682239482c518828c2),(494,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step19142 : Forces 15 137 13 [1,3,0,6,0,11,0,10,9,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step19143 : Forces 15 137 13 [1,3,0,6,0,11,0,10,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10018 : Forces 15 137 12 [1,3,0,6,0,11,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19139⟩, True.intro⟩, step19140⟩, True.intro⟩, step19141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19142⟩, step19143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10019 : Forces 15 137 12 [1,3,0,6,0,0,11,10,9,8,0,0,5,2] [] Required := by
  refine priced 10003 [(290,p 0xeba72d4396918b40b59caa6414834618830c2),(435,p 0x75d396a18b48b5a0aa239482c518828c2),(434,p 0x1d5cb5a879a294824418820c2)] ?_
  decide +kernel

theorem step10020 : Forces 15 137 12 [1,3,0,6,0,0,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step19144 : Forces 15 137 13 [1,3,0,6,0,0,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step19145 : Forces 15 137 13 [1,3,12,6,0,0,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step19146 : Forces 15 137 13 [1,3,0,6,12,0,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29657 : Forces 15 137 14 [1,3,0,6,0,12,0,10,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29658 : Forces 15 137 14 [1,3,13,6,0,12,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29659 : Forces 15 137 14 [1,3,0,6,13,12,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step35826 : Forces 15 137 15 [1,3,0,6,0,12,13,10,9,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35827 : Forces 15 137 15 [1,3,14,6,0,12,13,10,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35828 : Forces 15 137 15 [1,3,0,6,14,12,13,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step35829 : Forces 15 137 15 [1,3,0,6,0,12,13,10,9,8,14,11,5,2] [] Required := by
  refine collision 6 9 10 14 32 ?_
  decide +kernel

theorem step29660 : Forces 15 137 14 [1,3,0,6,0,12,13,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step35826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35827⟩, True.intro⟩, step35828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29661 : Forces 15 137 14 [1,3,0,6,0,12,0,10,9,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step19147 : Forces 15 137 13 [1,3,0,6,0,12,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29658⟩, True.intro⟩, step29659⟩, True.intro⟩, step29660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29662 : Forces 15 137 14 [1,3,0,6,0,0,12,10,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29663 : Forces 15 137 14 [1,3,13,6,0,0,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29664 : Forces 15 137 14 [1,3,0,6,13,0,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step35830 : Forces 15 137 15 [1,3,0,6,0,13,12,10,9,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35831 : Forces 15 137 15 [1,3,14,6,0,13,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35832 : Forces 15 137 15 [1,3,0,6,14,13,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 10 27 ?_
  decide +kernel

theorem step35833 : Forces 15 137 15 [1,3,0,6,0,13,12,10,9,8,14,11,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step29665 : Forces 15 137 14 [1,3,0,6,0,13,12,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step35830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35831⟩, True.intro⟩, step35832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29666 : Forces 15 137 14 [1,3,0,6,0,0,12,10,9,8,13,11,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step19148 : Forces 15 137 13 [1,3,0,6,0,0,12,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step29662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29663⟩, True.intro⟩, step29664⟩, step29665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19149 : Forces 15 137 13 [1,3,0,6,0,0,0,10,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step10021 : Forces 15 137 12 [1,3,0,6,0,0,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step19144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19145⟩, True.intro⟩, step19146⟩, step19147⟩, step19148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4559 : Forces 15 137 11 [1,3,0,6,0,0,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step10015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10016⟩, True.intro⟩, step10017⟩, step10018⟩, step10019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10020⟩, step10021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4560 : Forces 15 137 11 [1,3,0,6,0,0,0,0,9,8,10,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x1d398b1cc50e624baaaa6414834618830c2),(164,p 0x1d398b1cc50c624baa9a2394834518828c2),(164,p 0x1d398b1cc50c624baa99e394834518828c2),(164,p 0xe9cc58e628aaa99e39482c518828c2),(109,p 0xe9cc58c628aaa99e39482c518828c2),(55,p 0xe9cc58c628aaa99e394824418820c2),(328,p 0x74e62caa689a314824418820c2),(163,p 0xc63089e318c)] ?_
  decide +kernel

theorem step4561 : Forces 15 137 11 [1,3,0,6,0,0,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2226 : Forces 15 137 10 [1,3,0,6,0,0,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step4554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4555⟩, True.intro⟩, step4556⟩, step4557⟩, step4558⟩, step4559⟩, True.intro⟩, True.intro⟩, step4560⟩, step4561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2227 : Forces 15 137 10 [1,3,0,6,0,0,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a32baa9a2394834518828c2),(1,p 0x1d398b2eaa689e314824418820c2)] ?_
  decide +kernel

end Pure15L137
