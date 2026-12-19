import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13116 : Forces 15 137 12 [1,3,0,0,0,9,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step13117 : Forces 15 137 12 [1,3,11,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step23634 : Forces 15 137 13 [1,3,0,11,0,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23635 : Forces 15 137 13 [1,3,12,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36940 : Forces 15 137 15 [1,3,0,11,12,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36941 : Forces 15 137 15 [1,3,14,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36942 : Forces 15 137 15 [1,3,0,11,12,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step41251 : Forces 15 137 17 [1,3,0,11,12,9,0,6,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41252 : Forces 15 137 17 [1,3,16,11,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step42298 : Forces 15 137 18 [1,3,0,11,12,9,16,6,14,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42299 : Forces 15 137 18 [1,3,17,11,12,9,16,6,14,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42300 : Forces 15 137 18 [1,3,0,11,12,9,16,6,14,10,17,8,5,2] [] Required := by
  refine collision 3 6 10 14 32 ?_
  decide +kernel

theorem step41253 : Forces 15 137 17 [1,3,0,11,12,9,16,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41254 : Forces 15 137 17 [1,3,0,11,12,9,0,6,14,10,16,8,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step39514 : Forces 15 137 16 [1,3,0,11,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36943 : Forces 15 137 15 [1,3,0,11,12,9,0,6,14,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39514
  decide +kernel

theorem step36944 : Forces 15 137 15 [1,3,0,11,12,9,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step31993 : Forces 15 137 14 [1,3,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36942⟩, True.intro⟩, step36943⟩, True.intro⟩, step36944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23636 : Forces 15 137 13 [1,3,0,11,12,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31993
  decide +kernel

theorem step23637 : Forces 15 137 13 [1,3,0,11,0,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36945 : Forces 15 137 15 [1,3,0,11,0,9,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36946 : Forces 15 137 15 [1,3,14,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step41255 : Forces 15 137 17 [1,3,0,11,14,9,0,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41256 : Forces 15 137 17 [1,3,16,11,14,9,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1d2d6a2641cc)] ?_
  decide +kernel

theorem step41257 : Forces 15 137 17 [1,3,0,11,14,9,16,6,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41258 : Forces 15 137 17 [1,3,0,11,14,9,0,6,12,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 34 ?_
  decide +kernel

theorem step39515 : Forces 15 137 16 [1,3,0,11,14,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36947 : Forces 15 137 15 [1,3,0,11,14,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39515
  decide +kernel

theorem step41259 : Forces 15 137 17 [1,3,0,11,0,9,14,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41260 : Forces 15 137 17 [1,3,16,11,0,9,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step42301 : Forces 15 137 18 [1,3,0,11,16,9,14,6,12,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42302 : Forces 15 137 18 [1,3,17,11,16,9,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step42303 : Forces 15 137 18 [1,3,0,11,16,9,14,6,12,10,17,8,5,2] [] Required := by
  refine collision 6 9 10 14 32 ?_
  decide +kernel

theorem step41261 : Forces 15 137 17 [1,3,0,11,16,9,14,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41262 : Forces 15 137 17 [1,3,0,11,0,9,14,6,12,10,16,8,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step39516 : Forces 15 137 16 [1,3,0,11,0,9,14,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41260⟩, True.intro⟩, step41261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36948 : Forces 15 137 15 [1,3,0,11,0,9,14,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39516
  decide +kernel

theorem step36949 : Forces 15 137 15 [1,3,0,11,0,9,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31994 : Forces 15 137 14 [1,3,0,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36946⟩, True.intro⟩, step36947⟩, True.intro⟩, step36948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23638 : Forces 15 137 13 [1,3,0,11,0,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31994
  decide +kernel

theorem step23639 : Forces 15 137 13 [1,3,0,11,0,9,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step13118 : Forces 15 137 12 [1,3,0,11,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23635⟩, True.intro⟩, step23636⟩, True.intro⟩, step23637⟩, True.intro⟩, step23638⟩, True.intro⟩, step23639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23640 : Forces 15 137 13 [1,3,0,0,11,9,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23641 : Forces 15 137 13 [1,3,12,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36950 : Forces 15 137 15 [1,3,0,12,11,9,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step36951 : Forces 15 137 15 [1,3,14,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c8),(2,p 0x1d2d6a2e52504c839839ca),(2,p 0x16b59525282239cc)] ?_
  decide +kernel

theorem step36952 : Forces 15 137 15 [1,3,0,12,11,9,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step36953 : Forces 15 137 15 [1,3,0,12,11,9,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36954 : Forces 15 137 15 [1,3,0,12,11,9,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step31995 : Forces 15 137 14 [1,3,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36952⟩, True.intro⟩, step36953⟩, True.intro⟩, step36954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23642 : Forces 15 137 13 [1,3,0,12,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31995
  decide +kernel

theorem step36955 : Forces 15 137 15 [1,3,0,0,11,9,12,6,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step36956 : Forces 15 137 15 [1,3,14,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step36957 : Forces 15 137 15 [1,3,0,14,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a62d454a4a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step36958 : Forces 15 137 15 [1,3,0,0,11,9,12,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36959 : Forces 15 137 15 [1,3,0,0,11,9,12,6,0,10,14,8,5,2] [] Required := by
  refine collision 5 8 10 13 27 ?_
  decide +kernel

theorem step31996 : Forces 15 137 14 [1,3,0,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36956⟩, step36957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36958⟩, True.intro⟩, step36959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23643 : Forces 15 137 13 [1,3,0,0,11,9,12,6,0,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31996
  decide +kernel

theorem step36960 : Forces 15 137 15 [1,3,0,0,11,9,0,6,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e610728f34518828c2),(2,p 0x1d2d6a16b49320e60e728d24418820c2),(2,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step36961 : Forces 15 137 15 [1,3,14,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step41263 : Forces 15 137 17 [1,3,0,14,11,9,0,6,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41264 : Forces 15 137 17 [1,3,16,14,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step41265 : Forces 15 137 17 [1,3,0,14,11,9,16,6,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41266 : Forces 15 137 17 [1,3,0,14,11,9,0,6,12,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 34 ?_
  decide +kernel

theorem step39517 : Forces 15 137 16 [1,3,0,14,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36962 : Forces 15 137 15 [1,3,0,14,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39517
  decide +kernel

theorem step36963 : Forces 15 137 15 [1,3,0,0,11,9,14,6,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step36964 : Forces 15 137 15 [1,3,0,0,11,9,0,6,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31997 : Forces 15 137 14 [1,3,0,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36961⟩, step36962⟩, True.intro⟩, True.intro⟩, step36963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23644 : Forces 15 137 13 [1,3,0,0,11,9,0,6,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31997
  decide +kernel

theorem step23645 : Forces 15 137 13 [1,3,0,0,11,9,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13119 : Forces 15 137 12 [1,3,0,0,11,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23641⟩, step23642⟩, True.intro⟩, True.intro⟩, step23643⟩, True.intro⟩, step23644⟩, True.intro⟩, step23645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13120 : Forces 15 137 12 [1,3,0,0,0,9,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x74c5a8a94940a49c4a4c44d24418820c2),(834,p 0x3a62d454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23646 : Forces 15 137 13 [1,3,0,0,0,9,0,6,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23647 : Forces 15 137 13 [1,3,12,0,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36965 : Forces 15 137 15 [1,3,0,12,0,9,0,6,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36966 : Forces 15 137 15 [1,3,14,12,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step41267 : Forces 15 137 17 [1,3,0,12,14,9,0,6,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step41268 : Forces 15 137 17 [1,3,16,12,14,9,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step42495 : Forces 15 137 19 [1,3,0,12,14,9,16,6,11,10,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42496 : Forces 15 137 19 [1,3,18,12,14,9,16,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42497 : Forces 15 137 19 [1,3,0,12,14,9,16,6,11,10,18,8,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step42304 : Forces 15 137 18 [1,3,0,12,14,9,16,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41269 : Forces 15 137 17 [1,3,0,12,14,9,16,6,11,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step42304
  decide +kernel

theorem step41270 : Forces 15 137 17 [1,3,0,12,14,9,0,6,11,10,16,8,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step39518 : Forces 15 137 16 [1,3,0,12,14,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36967 : Forces 15 137 15 [1,3,0,12,14,9,0,6,11,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39518
  decide +kernel

theorem step41271 : Forces 15 137 17 [1,3,0,12,0,9,14,6,11,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41272 : Forces 15 137 17 [1,3,16,12,0,9,14,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step42498 : Forces 15 137 19 [1,3,0,12,16,9,14,6,11,10,0,8,5,2] [18] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42499 : Forces 15 137 19 [1,3,18,12,16,9,14,6,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step42500 : Forces 15 137 19 [1,3,0,12,16,9,14,6,11,10,18,8,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step42305 : Forces 15 137 18 [1,3,0,12,16,9,14,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step42498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41273 : Forces 15 137 17 [1,3,0,12,16,9,14,6,11,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step42305
  decide +kernel

theorem step41274 : Forces 15 137 17 [1,3,0,12,0,9,14,6,11,10,16,8,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step39519 : Forces 15 137 16 [1,3,0,12,0,9,14,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step41271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41272⟩, True.intro⟩, step41273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36968 : Forces 15 137 15 [1,3,0,12,0,9,14,6,11,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39519
  decide +kernel

theorem step36969 : Forces 15 137 15 [1,3,0,12,0,9,0,6,11,10,14,8,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step31998 : Forces 15 137 14 [1,3,0,12,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36966⟩, True.intro⟩, step36967⟩, True.intro⟩, step36968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23648 : Forces 15 137 13 [1,3,0,12,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31998
  decide +kernel

theorem step23649 : Forces 15 137 13 [1,3,0,0,12,9,0,6,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step23650 : Forces 15 137 13 [1,3,0,0,0,9,12,6,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step23651 : Forces 15 137 13 [1,3,0,0,0,9,0,6,11,10,12,8,5,2] [] Required := by
  refine collision 7 10 10 14 27 ?_
  decide +kernel

theorem step13121 : Forces 15 137 12 [1,3,0,0,0,9,0,6,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step23646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23647⟩, step23648⟩, step23649⟩, True.intro⟩, step23650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13122 : Forces 15 137 12 [1,3,0,0,0,9,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5720 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step13116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13117⟩, step13118⟩, step13119⟩, True.intro⟩, step13120⟩, True.intro⟩, step13121⟩, True.intro⟩, step13122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5721 : Forces 15 137 11 [1,3,0,0,0,9,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2495 : Forces 15 137 10 [1,3,0,0,0,0,9,6,0,0,0,8,5,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step2496 : Forces 15 137 10 [1,3,0,0,0,0,0,6,9,0,0,8,5,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

end Pure15L137
