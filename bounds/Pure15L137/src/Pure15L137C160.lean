import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5634 : Forces 15 137 11 [1,3,0,9,0,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a9a2394834518828c2),(2,p 0x3ae96b51729282689e314824418820c2),(2,p 0x3a5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5635 : Forces 15 137 11 [1,3,10,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(745,p 0x1d74e5a8c9694154d11ca40c51852882942),(106,p 0x1d74e5a8b94941344d18a40a51852882942),(213,p 0x3ab96b51529282279a2948),(106,p 0x3ab96b5152928227962948),(213,p 0x3a5ad65494a089e294a)] ?_
  decide +kernel

theorem step5636 : Forces 15 137 11 [1,3,0,9,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c8314398834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step12885 : Forces 15 137 12 [1,3,0,9,0,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12886 : Forces 15 137 12 [1,3,11,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0xeba72d45cb4a0a92731118a40c51862883142),(1429,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step12887 : Forces 15 137 12 [1,3,0,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0a94730939441c834618830c2),(465,p 0xeba72d464b4a0a92730839439c834518828c2),(232,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12888 : Forces 15 137 12 [1,3,0,9,0,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(81,p 0xeba72d464b4a0524e292622414834518828c2),(80,p 0xeba72d464b4a0524e29262239482c518828c2),(81,p 0xeba72d45cb4a0524e29262239482c518828c2),(645,p 0xeba72d45cb4a0524e25262239482c518828c2),(323,p 0x7592d6a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step23226 : Forces 15 137 13 [1,3,0,9,0,10,0,6,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step23227 : Forces 15 137 13 [1,3,12,9,0,10,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step23228 : Forces 15 137 13 [1,3,0,9,12,10,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb48c5a0a94730939441c834618830c2),(222,p 0x7572d6a2239cc24418820c2),(222,p 0x1d2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step23229 : Forces 15 137 13 [1,3,0,9,0,10,12,6,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(690,p 0x1d74e5a862d22d6822394834518828c2),(344,p 0xeba5ad42d691e314824418820c2),(173,p 0x7572d6a1a314824418820c2)] ?_
  decide +kernel

theorem step23230 : Forces 15 137 13 [1,3,0,9,0,10,0,6,11,8,12,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x74e62c731439891cc4172ce626414834618830c2),(416,p 0x1d398b1cc51524e622314834518828c2),(417,p 0xe9ac59320e61a314824418820c2)] ?_
  decide +kernel

theorem step23231 : Forces 15 137 13 [1,3,0,9,0,10,0,6,11,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12889 : Forces 15 137 12 [1,3,0,9,0,10,0,6,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23227⟩, True.intro⟩, step23228⟩, True.intro⟩, step23229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23230⟩, step23231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12890 : Forces 15 137 12 [1,3,0,9,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0xe9cc58e628b96941524e62239482c518828c2),(1,p 0x74e62cb94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step23232 : Forces 15 137 13 [1,3,0,9,0,10,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23233 : Forces 15 137 13 [1,3,12,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23234 : Forces 15 137 13 [1,3,0,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23235 : Forces 15 137 13 [1,3,0,9,0,10,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23236 : Forces 15 137 13 [1,3,0,9,0,10,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23237 : Forces 15 137 13 [1,3,0,9,0,10,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12891 : Forces 15 137 12 [1,3,0,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step23232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23233⟩, True.intro⟩, step23234⟩, True.intro⟩, step23235⟩, True.intro⟩, step23236⟩, True.intro⟩, step23237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5637 : Forces 15 137 11 [1,3,0,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12886⟩, True.intro⟩, step12887⟩, True.intro⟩, step12888⟩, True.intro⟩, step12889⟩, True.intro⟩, step12890⟩, step12891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5638 : Forces 15 137 11 [1,3,0,9,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x1d74e5a8c96940a49caa241482c518828c2),(702,p 0x1d74e5a8b96940a49c9a239482c518828c2),(351,p 0x1d64b5a8a94940949c89a294824418820c2),(351,p 0xc630318c)] ?_
  decide +kernel

theorem step12892 : Forces 15 137 12 [1,3,0,9,0,0,0,6,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a9a2394834518828c2),(2,p 0xeba5ad42d692689e314824418820c2),(2,p 0x74b5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step12893 : Forces 15 137 12 [1,3,11,9,0,0,0,6,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 24 ?_
  decide +kernel

theorem step12894 : Forces 15 137 12 [1,3,0,9,11,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0xeba72d4396918b417549314418834618830c2),(156,p 0xeba72d4316916b4154c8314398834518828c2),(312,p 0xeba72d42d6916b4154c831439882c518828c2),(469,p 0x74b5ac89a318a24318818c2)] ?_
  decide +kernel

theorem step12895 : Forces 15 137 12 [1,3,0,9,0,11,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d439691cb41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x3ad96b51320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step12896 : Forces 15 137 12 [1,3,0,9,0,0,11,6,10,8,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d396a18b48b5a0aa239482c518828c2),(1,p 0x3ae9ab50b5a49a239482c518828c2),(1,p 0x1d64b5a889a294824418820c2)] ?_
  decide +kernel

theorem step12897 : Forces 15 137 12 [1,3,0,9,0,0,0,6,10,8,11,0,5,2] [] Required := by
  refine priced 10003 [(164,p 0x74e62c731439892aaa6414834618830c2),(164,p 0x74e62c731431892a9a2394834518828c2),(164,p 0x74e62c731431892a99e394834518828c2),(164,p 0x3a7316398a2a99e39482c518828c2),(109,p 0x3a7316318a2a99e39482c518828c2),(55,p 0x3a7316318a2a99e394824418820c2),(328,p 0x1d398b2689a314824418820c2),(163,p 0x318c1e318c)] ?_
  decide +kernel

theorem step12898 : Forces 15 137 12 [1,3,0,9,0,0,0,6,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5639 : Forces 15 137 11 [1,3,0,9,0,0,0,6,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12893⟩, True.intro⟩, step12894⟩, step12895⟩, step12896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12897⟩, step12898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5640 : Forces 15 137 11 [1,3,0,9,0,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d398b1cc5192d282a9a2394834518828c2),(527,p 0x1d398b1cc5172d282a99e31482c518828c2)] ?_
  decide +kernel

theorem step12899 : Forces 15 137 12 [1,3,0,9,0,0,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step12900 : Forces 15 137 12 [1,3,11,9,0,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23238 : Forces 15 137 13 [1,3,0,9,11,0,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23239 : Forces 15 137 13 [1,3,12,9,11,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23240 : Forces 15 137 13 [1,3,0,9,11,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23241 : Forces 15 137 13 [1,3,0,9,11,0,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23242 : Forces 15 137 13 [1,3,0,9,11,0,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step23243 : Forces 15 137 13 [1,3,0,9,11,0,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step12901 : Forces 15 137 12 [1,3,0,9,11,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step23238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23239⟩, True.intro⟩, True.intro⟩, step23240⟩, step23241⟩, True.intro⟩, step23242⟩, True.intro⟩, step23243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23244 : Forces 15 137 13 [1,3,0,9,0,11,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23245 : Forces 15 137 13 [1,3,12,9,0,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31774 : Forces 15 137 14 [1,3,0,9,12,11,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31775 : Forces 15 137 14 [1,3,13,9,12,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31776 : Forces 15 137 14 [1,3,0,9,12,11,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step31777 : Forces 15 137 14 [1,3,0,9,12,11,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31778 : Forces 15 137 14 [1,3,0,9,12,11,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step23246 : Forces 15 137 13 [1,3,0,9,12,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31776⟩, True.intro⟩, step31777⟩, True.intro⟩, step31778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31779 : Forces 15 137 14 [1,3,0,9,0,11,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31780 : Forces 15 137 14 [1,3,13,9,0,11,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31781 : Forces 15 137 14 [1,3,0,9,13,11,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c524c34518828c2)] ?_
  decide +kernel

theorem step36694 : Forces 15 137 15 [1,3,0,9,0,11,12,6,13,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36695 : Forces 15 137 15 [1,3,14,9,0,11,12,6,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36696 : Forces 15 137 15 [1,3,0,9,14,11,12,6,13,8,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step36697 : Forces 15 137 15 [1,3,0,9,0,11,12,6,13,8,14,10,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step31782 : Forces 15 137 14 [1,3,0,9,0,11,12,6,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36695⟩, True.intro⟩, step36696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31783 : Forces 15 137 14 [1,3,0,9,0,11,12,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step23247 : Forces 15 137 13 [1,3,0,9,0,11,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31780⟩, True.intro⟩, step31781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31782⟩, True.intro⟩, step31783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31784 : Forces 15 137 14 [1,3,0,9,0,11,0,6,12,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31785 : Forces 15 137 14 [1,3,13,9,0,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step36698 : Forces 15 137 15 [1,3,0,9,13,11,0,6,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step36699 : Forces 15 137 15 [1,3,14,9,13,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36700 : Forces 15 137 15 [1,3,0,9,13,11,14,6,12,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36701 : Forces 15 137 15 [1,3,0,9,13,11,0,6,12,8,14,10,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step31786 : Forces 15 137 14 [1,3,0,9,13,11,0,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36702 : Forces 15 137 15 [1,3,0,9,0,11,13,6,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36703 : Forces 15 137 15 [1,3,14,9,0,11,13,6,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step41188 : Forces 15 137 17 [1,3,0,9,14,11,13,6,12,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step41189 : Forces 15 137 17 [1,3,16,9,14,11,13,6,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41190 : Forces 15 137 17 [1,3,0,9,14,11,13,6,12,8,16,10,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step39430 : Forces 15 137 16 [1,3,0,9,14,11,13,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step41188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36704 : Forces 15 137 15 [1,3,0,9,14,11,13,6,12,8,0,10,5,2] [] Required := by
  refine advance 11 13 ?_ step39430
  decide +kernel

theorem step36705 : Forces 15 137 15 [1,3,0,9,0,11,13,6,12,8,14,10,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step31787 : Forces 15 137 14 [1,3,0,9,0,11,13,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36703⟩, True.intro⟩, step36704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31788 : Forces 15 137 14 [1,3,0,9,0,11,0,6,12,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step23248 : Forces 15 137 13 [1,3,0,9,0,11,0,6,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31785⟩, True.intro⟩, step31786⟩, True.intro⟩, step31787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23249 : Forces 15 137 13 [1,3,0,9,0,11,0,6,0,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12902 : Forces 15 137 12 [1,3,0,9,0,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step23244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23245⟩, True.intro⟩, step23246⟩, True.intro⟩, step23247⟩, True.intro⟩, step23248⟩, True.intro⟩, step23249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12903 : Forces 15 137 12 [1,3,0,9,0,0,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12904 : Forces 15 137 12 [1,3,0,9,0,0,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step12905 : Forces 15 137 12 [1,3,0,9,0,0,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step5641 : Forces 15 137 11 [1,3,0,9,0,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12900⟩, True.intro⟩, step12901⟩, step12902⟩, step12903⟩, True.intro⟩, step12904⟩, True.intro⟩, step12905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2474 : Forces 15 137 10 [1,3,0,9,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5635⟩, True.intro⟩, step5636⟩, step5637⟩, step5638⟩, True.intro⟩, step5639⟩, True.intro⟩, step5640⟩, step5641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5642 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5643 : Forces 15 137 11 [1,3,10,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b9694154c831468c41852082902),(477,p 0x74b5aca9294113c63142108)] ?_
  decide +kernel

theorem step5644 : Forces 15 137 11 [1,3,0,10,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c8314398834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step12906 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23250 : Forces 15 137 13 [1,3,11,0,9,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step23251 : Forces 15 137 13 [1,3,11,12,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step23252 : Forces 15 137 13 [1,3,11,0,9,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step23253 : Forces 15 137 13 [1,3,11,0,9,10,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10000 [(154,p 0x75d396a1cb48c5a0b94730939478c41862083102),(615,p 0x75d396a18b48b5a0a94730939468c41862083102),(308,p 0xeae5ad44473982108),(308,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step23254 : Forces 15 137 13 [1,3,11,0,9,10,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step23255 : Forces 15 137 13 [1,3,11,0,9,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12907 : Forces 15 137 12 [1,3,11,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23251⟩, True.intro⟩, True.intro⟩, step23252⟩, True.intro⟩, step23253⟩, True.intro⟩, step23254⟩, step23255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12908 : Forces 15 137 12 [1,3,0,11,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d464b4a0a94730939441c834618830c2),(465,p 0xeba72d464b4a0a92730839439c834518828c2),(232,p 0xeba72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23256 : Forces 15 137 13 [1,3,0,0,9,10,11,6,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step23257 : Forces 15 137 13 [1,3,12,0,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(256,p 0x75d396a2e5a50292714930949488c41862083102),(641,p 0x3ae9cb5172d2814938949868a41852082902),(385,p 0xeae5ad45494a02108),(256,p 0xe96b5894a42108)] ?_
  decide +kernel

theorem step23258 : Forces 15 137 13 [1,3,0,12,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step23259 : Forces 15 137 13 [1,3,0,0,9,10,11,6,12,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b40f34518828c2),(2,p 0x75d2d6a16b48d24418820c2),(2,p 0xe96b5891c318818c2)] ?_
  decide +kernel

theorem step23260 : Forces 15 137 13 [1,3,0,0,9,10,11,6,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a7316398a2e5a50292712930d2c518828c2)] ?_
  decide +kernel

theorem step23261 : Forces 15 137 13 [1,3,0,0,9,10,11,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12909 : Forces 15 137 12 [1,3,0,0,9,10,11,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step23256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23257⟩, step23258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23259⟩, True.intro⟩, step23260⟩, step23261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12910 : Forces 15 137 12 [1,3,0,0,9,10,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step12911 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step23262 : Forces 15 137 13 [1,3,0,0,9,10,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23263 : Forces 15 137 13 [1,3,12,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23264 : Forces 15 137 13 [1,3,0,12,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23265 : Forces 15 137 13 [1,3,0,0,9,10,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23266 : Forces 15 137 13 [1,3,0,0,9,10,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23267 : Forces 15 137 13 [1,3,0,0,9,10,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12912 : Forces 15 137 12 [1,3,0,0,9,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step23262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23263⟩, step23264⟩, True.intro⟩, True.intro⟩, step23265⟩, True.intro⟩, step23266⟩, True.intro⟩, step23267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5645 : Forces 15 137 11 [1,3,0,0,9,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12907⟩, step12908⟩, True.intro⟩, True.intro⟩, step12909⟩, True.intro⟩, step12910⟩, True.intro⟩, step12911⟩, step12912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5646 : Forces 15 137 11 [1,3,0,0,9,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1d74e5a8b96940a49c990628f2c518828c2),(477,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step5647 : Forces 15 137 11 [1,3,0,0,9,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x1d74e5a872d231682ea94629134618830c2),(166,p 0x1d74e5a86ad22d682aa92628f34618830c2),(500,p 0x1d74e5a85ad22d682a990628d2c518828c2),(500,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step5648 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1d398b1cc5172d282a990628d2c518828c2)] ?_
  decide +kernel

theorem step12913 : Forces 15 137 12 [1,3,0,0,9,0,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step12914 : Forces 15 137 12 [1,3,11,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23268 : Forces 15 137 13 [1,3,0,11,9,0,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step23269 : Forces 15 137 13 [1,3,12,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23270 : Forces 15 137 13 [1,3,0,11,9,12,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23271 : Forces 15 137 13 [1,3,0,11,9,0,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d45cb4a0524e4c831439882c518828c2),(555,p 0x3a6ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23272 : Forces 15 137 13 [1,3,0,11,9,0,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step23273 : Forces 15 137 13 [1,3,0,11,9,0,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step12915 : Forces 15 137 12 [1,3,0,11,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step23268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23269⟩, True.intro⟩, True.intro⟩, step23270⟩, step23271⟩, True.intro⟩, step23272⟩, True.intro⟩, step23273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23274 : Forces 15 137 13 [1,3,0,0,9,11,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23275 : Forces 15 137 13 [1,3,12,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23276 : Forces 15 137 13 [1,3,0,12,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step31789 : Forces 15 137 14 [1,3,0,0,9,11,12,6,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31790 : Forces 15 137 14 [1,3,13,0,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31791 : Forces 15 137 14 [1,3,0,13,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c524c34518828c2)] ?_
  decide +kernel

theorem step31792 : Forces 15 137 14 [1,3,0,0,9,11,12,6,13,8,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x74e5a872d2316816b39134618830c2),(2,p 0x16b58b1c318818c2),(1,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step31793 : Forces 15 137 14 [1,3,0,0,9,11,12,6,0,8,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step23277 : Forces 15 137 13 [1,3,0,0,9,11,12,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step31789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31790⟩, step31791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31792⟩, True.intro⟩, step31793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23278 : Forces 15 137 13 [1,3,0,0,9,11,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step23279 : Forces 15 137 13 [1,3,0,0,9,11,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step12916 : Forces 15 137 12 [1,3,0,0,9,11,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step23274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23275⟩, step23276⟩, True.intro⟩, True.intro⟩, step23277⟩, True.intro⟩, step23278⟩, True.intro⟩, step23279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12917 : Forces 15 137 12 [1,3,0,0,9,0,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step12918 : Forces 15 137 12 [1,3,0,0,9,0,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step12919 : Forces 15 137 12 [1,3,0,0,9,0,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step5649 : Forces 15 137 11 [1,3,0,0,9,0,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12914⟩, step12915⟩, True.intro⟩, step12916⟩, step12917⟩, True.intro⟩, step12918⟩, True.intro⟩, step12919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2475 : Forces 15 137 10 [1,3,0,0,9,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5643⟩, step5644⟩, True.intro⟩, step5645⟩, step5646⟩, True.intro⟩, step5647⟩, True.intro⟩, step5648⟩, step5649⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
