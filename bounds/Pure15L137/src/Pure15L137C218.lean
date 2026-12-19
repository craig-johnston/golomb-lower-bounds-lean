import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6306 : Forces 15 137 11 [1,3,0,9,0,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a9a2394834518828c2),(2,p 0x3ae96b51729282689e314824418820c2),(2,p 0x3a5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step6307 : Forces 15 137 11 [1,3,10,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(745,p 0x1d74e5a8c9694154d11ca40c51852882942),(106,p 0x1d74e5a8b94941344d18a40a51852882942),(213,p 0x3ab96b51529282279a2948),(106,p 0x3ab96b5152928227962948),(213,p 0x3a5ad65494a089e294a)] ?_
  decide +kernel

theorem step6308 : Forces 15 137 11 [1,3,0,9,10,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c8314398834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step14698 : Forces 15 137 12 [1,3,0,9,0,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14699 : Forces 15 137 12 [1,3,11,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(519,p 0xeba72d464b4a0a9473111ca40c51862883142),(130,p 0x1d74e5a8b94941120e61a3148),(909,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step14700 : Forces 15 137 12 [1,3,0,9,11,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step14701 : Forces 15 137 12 [1,3,0,9,0,10,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262239482c518828c2),(1,p 0xeba72d45cb4a0524e25262239482c518828c2),(1,p 0x3ac96b51529281a294824418820c2)] ?_
  decide +kernel

theorem step26046 : Forces 15 137 13 [1,3,0,9,0,10,0,8,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step26047 : Forces 15 137 13 [1,3,12,9,0,10,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step26048 : Forces 15 137 13 [1,3,0,9,12,10,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x75d396a18b48b5a0a94730839439c834618830c2),(454,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step26049 : Forces 15 137 13 [1,3,0,9,0,10,12,8,11,6,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x1d74e5a862d22d6822394834518828c2),(278,p 0x7592d6a1a294824418820c2)] ?_
  decide +kernel

theorem step26050 : Forces 15 137 13 [1,3,0,9,0,10,0,8,11,6,12,0,5,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step26051 : Forces 15 137 13 [1,3,0,9,0,10,0,8,11,6,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step14702 : Forces 15 137 12 [1,3,0,9,0,10,0,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26047⟩, True.intro⟩, step26048⟩, True.intro⟩, step26049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26050⟩, step26051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14703 : Forces 15 137 12 [1,3,0,9,0,10,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0xe9cc58e628c96941524e622394834518828c2),(527,p 0xe9cc58e628b96941524e61e31482c518828c2)] ?_
  decide +kernel

theorem step26052 : Forces 15 137 13 [1,3,0,9,0,10,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26053 : Forces 15 137 13 [1,3,12,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step26054 : Forces 15 137 13 [1,3,0,9,12,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step33619 : Forces 15 137 14 [1,3,0,9,0,10,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33620 : Forces 15 137 14 [1,3,13,9,0,10,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33621 : Forces 15 137 14 [1,3,0,9,13,10,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step37668 : Forces 15 137 15 [1,3,0,9,0,10,12,8,13,6,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37669 : Forces 15 137 15 [1,3,14,9,0,10,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step37670 : Forces 15 137 15 [1,3,0,9,14,10,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step37671 : Forces 15 137 15 [1,3,0,9,0,10,12,8,13,6,14,11,5,2] [] Required := by
  refine collision 5 8 10 13 30 ?_
  decide +kernel

theorem step33622 : Forces 15 137 14 [1,3,0,9,0,10,12,8,13,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step37668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37669⟩, True.intro⟩, step37670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33623 : Forces 15 137 14 [1,3,0,9,0,10,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step26055 : Forces 15 137 13 [1,3,0,9,0,10,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33620⟩, True.intro⟩, step33621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33622⟩, True.intro⟩, step33623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26056 : Forces 15 137 13 [1,3,0,9,0,10,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step26057 : Forces 15 137 13 [1,3,0,9,0,10,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14704 : Forces 15 137 12 [1,3,0,9,0,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26053⟩, True.intro⟩, step26054⟩, True.intro⟩, step26055⟩, True.intro⟩, step26056⟩, True.intro⟩, step26057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6309 : Forces 15 137 11 [1,3,0,9,0,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14699⟩, True.intro⟩, step14700⟩, True.intro⟩, step14701⟩, True.intro⟩, step14702⟩, True.intro⟩, step14703⟩, step14704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6310 : Forces 15 137 11 [1,3,0,9,0,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d74e5a8c96940a49caa239482c518828c2),(1,p 0x1d74e5a8b96940a49c9a239482c518828c2),(1,p 0x1d74e5a8b94940a49c9a239482c518828c2),(1,p 0x1d64b5a8a94940949c89a294824418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step6311 : Forces 15 137 11 [1,3,0,9,0,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(286,p 0x1d74e5a872d231682eaa6414834618830c2),(47,p 0x1d74e5a872d231682aaa2394834618830c2),(381,p 0x1d74e5a862d22d682aaa239482c518828c2),(429,p 0x7572d6a2279a294824418820c2)] ?_
  decide +kernel

theorem step6312 : Forces 15 137 11 [1,3,0,9,0,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d398b1cc5192d282a9a2394834518828c2),(527,p 0x1d398b1cc5172d282a99e31482c518828c2)] ?_
  decide +kernel

theorem step14705 : Forces 15 137 12 [1,3,0,9,0,0,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14706 : Forces 15 137 12 [1,3,11,9,0,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step26058 : Forces 15 137 13 [1,3,0,9,11,0,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step26059 : Forces 15 137 13 [1,3,12,9,11,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26060 : Forces 15 137 13 [1,3,0,9,11,12,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839441c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step26061 : Forces 15 137 13 [1,3,0,9,11,0,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step26062 : Forces 15 137 13 [1,3,0,9,11,0,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step26063 : Forces 15 137 13 [1,3,0,9,11,0,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step14707 : Forces 15 137 12 [1,3,0,9,11,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26059⟩, True.intro⟩, True.intro⟩, step26060⟩, step26061⟩, True.intro⟩, step26062⟩, True.intro⟩, step26063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26064 : Forces 15 137 13 [1,3,0,9,0,11,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26065 : Forces 15 137 13 [1,3,12,9,0,11,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26066 : Forces 15 137 13 [1,3,0,9,12,11,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839441c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step33624 : Forces 15 137 14 [1,3,0,9,0,11,12,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33625 : Forces 15 137 14 [1,3,13,9,0,11,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33626 : Forces 15 137 14 [1,3,0,9,13,11,12,8,0,6,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step37672 : Forces 15 137 15 [1,3,0,9,0,11,12,8,13,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37673 : Forces 15 137 15 [1,3,14,9,0,11,12,8,13,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37674 : Forces 15 137 15 [1,3,0,9,14,11,12,8,13,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step37675 : Forces 15 137 15 [1,3,0,9,0,11,12,8,13,6,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step33627 : Forces 15 137 14 [1,3,0,9,0,11,12,8,13,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37673⟩, True.intro⟩, step37674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33628 : Forces 15 137 14 [1,3,0,9,0,11,12,8,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step26067 : Forces 15 137 13 [1,3,0,9,0,11,12,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33625⟩, True.intro⟩, step33626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33627⟩, True.intro⟩, step33628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33629 : Forces 15 137 14 [1,3,0,9,0,11,0,8,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step33630 : Forces 15 137 14 [1,3,13,9,0,11,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step37676 : Forces 15 137 15 [1,3,0,9,13,11,0,8,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step37677 : Forces 15 137 15 [1,3,14,9,13,11,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37678 : Forces 15 137 15 [1,3,0,9,13,11,14,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step37679 : Forces 15 137 15 [1,3,0,9,13,11,0,8,12,6,14,10,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step33631 : Forces 15 137 14 [1,3,0,9,13,11,0,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37680 : Forces 15 137 15 [1,3,0,9,0,11,13,8,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37681 : Forces 15 137 15 [1,3,14,9,0,11,13,8,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step41637 : Forces 15 137 17 [1,3,0,9,14,11,13,8,12,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step41638 : Forces 15 137 17 [1,3,16,9,14,11,13,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41639 : Forces 15 137 17 [1,3,0,9,14,11,13,8,12,6,16,10,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step40034 : Forces 15 137 16 [1,3,0,9,14,11,13,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step41637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37682 : Forces 15 137 15 [1,3,0,9,14,11,13,8,12,6,0,10,5,2] [] Required := by
  refine advance 11 13 ?_ step40034
  decide +kernel

theorem step37683 : Forces 15 137 15 [1,3,0,9,0,11,13,8,12,6,14,10,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step33632 : Forces 15 137 14 [1,3,0,9,0,11,13,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37681⟩, True.intro⟩, step37682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33633 : Forces 15 137 14 [1,3,0,9,0,11,0,8,12,6,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step26068 : Forces 15 137 13 [1,3,0,9,0,11,0,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33630⟩, True.intro⟩, step33631⟩, True.intro⟩, step33632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26069 : Forces 15 137 13 [1,3,0,9,0,11,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14708 : Forces 15 137 12 [1,3,0,9,0,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26065⟩, True.intro⟩, step26066⟩, True.intro⟩, step26067⟩, True.intro⟩, step26068⟩, True.intro⟩, step26069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26070 : Forces 15 137 13 [1,3,0,9,0,0,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26071 : Forces 15 137 13 [1,3,12,9,0,0,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26072 : Forces 15 137 13 [1,3,0,9,12,0,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33634 : Forces 15 137 14 [1,3,0,9,0,12,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step33635 : Forces 15 137 14 [1,3,13,9,0,12,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33636 : Forces 15 137 14 [1,3,0,9,13,12,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step33637 : Forces 15 137 14 [1,3,0,9,0,12,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33638 : Forces 15 137 14 [1,3,0,9,0,12,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step26073 : Forces 15 137 13 [1,3,0,9,0,12,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33635⟩, True.intro⟩, step33636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33637⟩, True.intro⟩, step33638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33639 : Forces 15 137 14 [1,3,0,9,0,0,11,8,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step33640 : Forces 15 137 14 [1,3,13,9,0,0,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step37684 : Forces 15 137 15 [1,3,0,9,13,0,11,8,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step37685 : Forces 15 137 15 [1,3,14,9,13,0,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step41640 : Forces 15 137 17 [1,3,0,9,13,14,11,8,12,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step41641 : Forces 15 137 17 [1,3,16,9,13,14,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step41642 : Forces 15 137 17 [1,3,0,9,13,14,11,8,12,6,16,10,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step40035 : Forces 15 137 16 [1,3,0,9,13,14,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step41640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37686 : Forces 15 137 15 [1,3,0,9,13,14,11,8,12,6,0,10,5,2] [] Required := by
  refine advance 11 13 ?_ step40035
  decide +kernel

theorem step37687 : Forces 15 137 15 [1,3,0,9,13,0,11,8,12,6,14,10,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step33641 : Forces 15 137 14 [1,3,0,9,13,0,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step37684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37685⟩, True.intro⟩, True.intro⟩, step37686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33642 : Forces 15 137 14 [1,3,0,9,0,13,11,8,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(769,p 0x74e5a862d22d682239482c518828c2),(513,p 0x192d6a1a294824418820c2)] ?_
  decide +kernel

theorem step33643 : Forces 15 137 14 [1,3,0,9,0,0,11,8,12,6,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step26074 : Forces 15 137 13 [1,3,0,9,0,0,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33640⟩, True.intro⟩, step33641⟩, step33642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26075 : Forces 15 137 13 [1,3,0,9,0,0,11,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14709 : Forces 15 137 12 [1,3,0,9,0,0,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26071⟩, True.intro⟩, step26072⟩, step26073⟩, True.intro⟩, True.intro⟩, step26074⟩, True.intro⟩, step26075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14710 : Forces 15 137 12 [1,3,0,9,0,0,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14711 : Forces 15 137 12 [1,3,0,9,0,0,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6313 : Forces 15 137 11 [1,3,0,9,0,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14706⟩, True.intro⟩, step14707⟩, step14708⟩, step14709⟩, True.intro⟩, step14710⟩, True.intro⟩, step14711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2609 : Forces 15 137 10 [1,3,0,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6307⟩, True.intro⟩, step6308⟩, step6309⟩, step6310⟩, True.intro⟩, step6311⟩, True.intro⟩, step6312⟩, step6313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6314 : Forces 15 137 11 [1,3,0,0,9,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14712 : Forces 15 137 12 [1,3,10,0,9,0,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c9694154c831478c41852082902),(2,p 0x1d74b5a8b94941344731468841842082102),(2,p 0x74b5aca9294113c63142108)] ?_
  decide +kernel

theorem step14713 : Forces 15 137 12 [1,3,10,11,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a99062873103186),(2,p 0x1d74b5a8b9494134473143188),(2,p 0x3a5ad65494a089e318a)] ?_
  decide +kernel

theorem step14714 : Forces 15 137 12 [1,3,10,0,9,11,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0xeba72d45cb4a0a92730839478c41862083102),(702,p 0xeba72d45cb4a0a92730839468c41852082902),(527,p 0x7572d6a2a4a504473982108),(175,p 0x74b5aca92940839c2108)] ?_
  decide +kernel

theorem step26076 : Forces 15 137 13 [1,3,10,0,9,0,11,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step26077 : Forces 15 137 13 [1,3,10,12,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step26078 : Forces 15 137 13 [1,3,10,0,9,12,11,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step26079 : Forces 15 137 13 [1,3,10,0,9,0,11,8,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb50b5a45ad04c831468a41852082902),(454,p 0x3ae98b50b5a45ad04c831468a41852082902),(909,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step26080 : Forces 15 137 13 [1,3,10,0,9,0,11,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step26081 : Forces 15 137 13 [1,3,10,0,9,0,11,8,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14715 : Forces 15 137 12 [1,3,10,0,9,0,11,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26077⟩, True.intro⟩, step26078⟩, True.intro⟩, True.intro⟩, step26079⟩, True.intro⟩, step26080⟩, step26081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14716 : Forces 15 137 12 [1,3,10,0,9,0,0,8,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0xeba72d4396918b41754931478c41862083102),(322,p 0xeba72d42d6916b4154c831468a41852082902),(968,p 0xeae5ad444f18c5162106)] ?_
  decide +kernel

theorem step14717 : Forces 15 137 12 [1,3,10,0,9,0,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c9694154c831478c41852082902),(434,p 0xe630a9294113c63142108)] ?_
  decide +kernel

theorem step14718 : Forces 15 137 12 [1,3,10,0,9,0,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x74e5a8c96941544831468a41852082902),(454,p 0x74e5a8b94941544831468a41852082902),(909,p 0x2d6b1494913463142108),(909,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step6315 : Forces 15 137 11 [1,3,10,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14713⟩, True.intro⟩, step14714⟩, step14715⟩, True.intro⟩, step14716⟩, True.intro⟩, step14717⟩, step14718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6316 : Forces 15 137 11 [1,3,0,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c8314398834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step14719 : Forces 15 137 12 [1,3,0,0,9,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26082 : Forces 15 137 13 [1,3,11,0,9,10,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step26083 : Forces 15 137 13 [1,3,11,12,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step26084 : Forces 15 137 13 [1,3,11,0,9,10,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step26085 : Forces 15 137 13 [1,3,11,0,9,10,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(364,p 0x75d396a1cb48c5a0a94730939478c41862083102),(363,p 0x75d396a18b48b5a0a94730939478c41862083102),(364,p 0xeae5ad44473982108),(182,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step26086 : Forces 15 137 13 [1,3,11,0,9,10,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c73145cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step26087 : Forces 15 137 13 [1,3,11,0,9,10,0,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step14720 : Forces 15 137 12 [1,3,11,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26083⟩, True.intro⟩, True.intro⟩, step26084⟩, True.intro⟩, step26085⟩, True.intro⟩, step26086⟩, step26087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14721 : Forces 15 137 12 [1,3,0,11,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(268,p 0xeba72d464b4a0a94730939441c834618830c2),(625,p 0xeba72d464b4a0a92730839439c834518828c2),(89,p 0x3ab96b51529282239cc24418820c2),(179,p 0xc6304a52)] ?_
  decide +kernel

theorem step14722 : Forces 15 137 12 [1,3,0,0,9,10,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14723 : Forces 15 137 12 [1,3,0,0,9,10,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step14724 : Forces 15 137 12 [1,3,0,0,9,10,0,8,0,6,11,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628c96941524e610728f34518828c2),(1,p 0xe9cc58e628c96941524e610728d2c518828c2)] ?_
  decide +kernel

theorem step26088 : Forces 15 137 13 [1,3,0,0,9,10,0,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26089 : Forces 15 137 13 [1,3,12,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step26090 : Forces 15 137 13 [1,3,0,12,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step33644 : Forces 15 137 14 [1,3,0,0,9,10,12,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33645 : Forces 15 137 14 [1,3,13,0,9,10,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33646 : Forces 15 137 14 [1,3,0,13,9,10,12,8,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step33647 : Forces 15 137 14 [1,3,0,0,9,10,12,8,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33648 : Forces 15 137 14 [1,3,0,0,9,10,12,8,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 10 14 31 ?_
  decide +kernel

theorem step26091 : Forces 15 137 13 [1,3,0,0,9,10,12,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33645⟩, step33646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33647⟩, True.intro⟩, step33648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26092 : Forces 15 137 13 [1,3,0,0,9,10,0,8,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step26093 : Forces 15 137 13 [1,3,0,0,9,10,0,8,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14725 : Forces 15 137 12 [1,3,0,0,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step26088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26089⟩, step26090⟩, True.intro⟩, True.intro⟩, step26091⟩, True.intro⟩, step26092⟩, True.intro⟩, step26093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6317 : Forces 15 137 11 [1,3,0,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14720⟩, step14721⟩, True.intro⟩, True.intro⟩, step14722⟩, True.intro⟩, step14723⟩, True.intro⟩, step14724⟩, step14725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14726 : Forces 15 137 12 [1,3,0,0,9,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26094 : Forces 15 137 13 [1,3,11,0,9,0,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step26095 : Forces 15 137 13 [1,3,11,12,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step26096 : Forces 15 137 13 [1,3,11,0,9,12,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step26097 : Forces 15 137 13 [1,3,11,0,9,0,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26098 : Forces 15 137 13 [1,3,11,0,9,0,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step26099 : Forces 15 137 13 [1,3,11,0,9,0,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d45ca4a0524e44831468a41852082902),(1,p 0x2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step14727 : Forces 15 137 12 [1,3,11,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26095⟩, True.intro⟩, step26096⟩, True.intro⟩, True.intro⟩, step26097⟩, True.intro⟩, step26098⟩, step26099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14728 : Forces 15 137 12 [1,3,0,11,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xeba72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step26100 : Forces 15 137 13 [1,3,0,0,9,11,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step26101 : Forces 15 137 13 [1,3,12,0,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 9996 [(128,p 0x75d396a2e5a50292714930949478c41862083102),(513,p 0x3ae9cb5172d2814938949878a41852082902),(256,p 0x3ae9cb517292814938949878a41852082902),(641,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step26102 : Forces 15 137 13 [1,3,0,12,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step26103 : Forces 15 137 13 [1,3,0,0,9,11,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step26104 : Forces 15 137 13 [1,3,0,0,9,11,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step33649 : Forces 15 137 14 [1,3,0,0,9,11,10,8,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33650 : Forces 15 137 14 [1,3,13,0,9,11,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33651 : Forces 15 137 14 [1,3,0,13,9,11,10,8,0,6,0,12,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33652 : Forces 15 137 14 [1,3,0,0,9,11,10,8,13,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step33653 : Forces 15 137 14 [1,3,0,0,9,11,10,8,0,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step26105 : Forces 15 137 13 [1,3,0,0,9,11,10,8,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33650⟩, step33651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33652⟩, True.intro⟩, step33653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14729 : Forces 15 137 12 [1,3,0,0,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step26100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26101⟩, step26102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26103⟩, True.intro⟩, step26104⟩, step26105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14730 : Forces 15 137 12 [1,3,0,0,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x75d396a18b48b5a0a90628f2c518828c2),(1,p 0x1d5cb5a878c628b24318818c2)] ?_
  decide +kernel

theorem step14731 : Forces 15 137 12 [1,3,0,0,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96940a49c990628f34518828c2),(434,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14732 : Forces 15 137 12 [1,3,0,0,9,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step6318 : Forces 15 137 11 [1,3,0,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14727⟩, step14728⟩, True.intro⟩, step14729⟩, True.intro⟩, True.intro⟩, step14730⟩, True.intro⟩, step14731⟩, step14732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6319 : Forces 15 137 11 [1,3,0,0,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x1d74e5a872d231682ea94629134618830c2),(445,p 0x1d74e5a862d22d682a990628f34518828c2),(222,p 0x7572d6a2278c628b24318818c2),(667,p 0x7572d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6320 : Forces 15 137 11 [1,3,0,0,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5192d282a990628f34518828c2),(434,p 0x1cc61525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14733 : Forces 15 137 12 [1,3,0,0,9,0,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14734 : Forces 15 137 12 [1,3,11,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step26106 : Forces 15 137 13 [1,3,0,11,9,0,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74b5a8b949413447314318824418820c2),(2,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step26107 : Forces 15 137 13 [1,3,12,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26108 : Forces 15 137 13 [1,3,0,11,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step26109 : Forces 15 137 13 [1,3,0,11,9,0,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step26110 : Forces 15 137 13 [1,3,0,11,9,0,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step26111 : Forces 15 137 13 [1,3,0,11,9,0,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc9694154c8314398834518828c2),(2,p 0xb949413447314318824418820c2),(2,p 0x5494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step14735 : Forces 15 137 12 [1,3,0,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26107⟩, True.intro⟩, True.intro⟩, step26108⟩, step26109⟩, True.intro⟩, step26110⟩, True.intro⟩, step26111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26112 : Forces 15 137 13 [1,3,0,0,9,11,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step26113 : Forces 15 137 13 [1,3,12,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26114 : Forces 15 137 13 [1,3,0,12,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 69 [(3,p 0x3a72d474b4a0a94730939441c834618830c2),(1,p 0x3a72d46cb4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c834618830c2),(1,p 0x3a72d45ca4a0a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step26115 : Forces 15 137 13 [1,3,0,0,9,11,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step26116 : Forces 15 137 13 [1,3,0,0,9,11,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step26117 : Forces 15 137 13 [1,3,0,0,9,11,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14736 : Forces 15 137 12 [1,3,0,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26113⟩, step26114⟩, True.intro⟩, True.intro⟩, step26115⟩, True.intro⟩, step26116⟩, True.intro⟩, step26117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26118 : Forces 15 137 13 [1,3,0,0,9,0,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step26119 : Forces 15 137 13 [1,3,12,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step26120 : Forces 15 137 13 [1,3,0,12,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step33654 : Forces 15 137 14 [1,3,0,0,9,12,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33655 : Forces 15 137 14 [1,3,13,0,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33656 : Forces 15 137 14 [1,3,0,13,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 21 [(1,p 0xe9cb51b2d2814938a4984a4a34618830c2),(1,p 0x74e5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step33657 : Forces 15 137 14 [1,3,0,0,9,12,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33658 : Forces 15 137 14 [1,3,0,0,9,12,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step26121 : Forces 15 137 13 [1,3,0,0,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33655⟩, step33656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33657⟩, True.intro⟩, step33658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26122 : Forces 15 137 13 [1,3,0,0,9,0,11,8,12,6,0,10,5,2] [] Required := by
  refine priced 10002 [(185,p 0x3a72d4396918b40b59ca94629134618830c2),(556,p 0x1d396a18b48b5a0990628f2c518828c2),(185,p 0x5cb5a878c628b1c318818c2),(741,p 0xb5ac68c628b1c318818c2)] ?_
  decide +kernel

theorem step26123 : Forces 15 137 13 [1,3,0,0,9,0,11,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14737 : Forces 15 137 12 [1,3,0,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step26118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26119⟩, step26120⟩, True.intro⟩, step26121⟩, True.intro⟩, True.intro⟩, step26122⟩, True.intro⟩, step26123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14738 : Forces 15 137 12 [1,3,0,0,9,0,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14739 : Forces 15 137 12 [1,3,0,0,9,0,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6321 : Forces 15 137 11 [1,3,0,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14734⟩, step14735⟩, True.intro⟩, step14736⟩, step14737⟩, True.intro⟩, step14738⟩, True.intro⟩, step14739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2610 : Forces 15 137 10 [1,3,0,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6315⟩, step6316⟩, True.intro⟩, step6317⟩, step6318⟩, True.intro⟩, step6319⟩, True.intro⟩, step6320⟩, step6321⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
