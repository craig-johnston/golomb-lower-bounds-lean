import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9924 : Forces 15 137 12 [1,3,0,6,0,0,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step9925 : Forces 15 137 12 [1,3,11,6,0,0,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step18952 : Forces 15 137 13 [1,3,0,6,11,0,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step18953 : Forces 15 137 13 [1,3,12,6,11,0,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18954 : Forces 15 137 13 [1,3,0,6,11,12,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 9997 [(417,p 0x3ae9ca48b520a92730939441c834618830c2),(416,p 0x3ae98a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step29452 : Forces 15 137 14 [1,3,0,6,11,0,12,10,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step29453 : Forces 15 137 14 [1,3,13,6,11,0,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29454 : Forces 15 137 14 [1,3,0,6,11,13,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step38663 : Forces 15 137 16 [1,3,0,6,11,0,12,10,8,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step38664 : Forces 15 137 16 [1,3,15,6,11,0,12,10,8,13,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step42548 : Forces 15 137 20 [1,3,0,6,11,15,12,10,8,13,0,9,5,2] [19] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42549 : Forces 15 137 20 [1,3,19,6,11,15,12,10,8,13,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step42550 : Forces 15 137 20 [1,3,0,6,11,15,12,10,8,13,19,9,5,2] [] Required := by
  refine collision 4 8 9 14 48 ?_
  decide +kernel

theorem step42465 : Forces 15 137 19 [1,3,0,6,11,15,12,10,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step42548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42091 : Forces 15 137 18 [1,3,0,6,11,15,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 7 9 ?_ step42465
  decide +kernel

theorem step40551 : Forces 15 137 17 [1,3,0,6,11,15,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 3 5 ?_ step42091
  decide +kernel

theorem step38665 : Forces 15 137 16 [1,3,0,6,11,15,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40551
  decide +kernel

theorem step38666 : Forces 15 137 16 [1,3,0,6,11,0,12,10,8,13,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35752 : Forces 15 137 15 [1,3,0,6,11,0,12,10,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step38663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38664⟩, True.intro⟩, True.intro⟩, step38665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29455 : Forces 15 137 14 [1,3,0,6,11,0,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35752
  decide +kernel

theorem step29456 : Forces 15 137 14 [1,3,0,6,11,0,12,10,8,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step18955 : Forces 15 137 13 [1,3,0,6,11,0,12,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29453⟩, True.intro⟩, True.intro⟩, step29454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29455⟩, step29456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29457 : Forces 15 137 14 [1,3,0,6,11,0,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b4154c8314398834518828c2),(2,p 0x1d2d6a16b493447314318824418820c2),(2,p 0xb5ac89e318a1c318818c2)] ?_
  decide +kernel

theorem step29458 : Forces 15 137 14 [1,3,13,6,11,0,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29459 : Forces 15 137 14 [1,3,0,6,11,13,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38667 : Forces 15 137 16 [1,3,0,6,11,0,13,10,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step38668 : Forces 15 137 16 [1,3,15,6,11,0,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step42551 : Forces 15 137 20 [1,3,0,6,11,15,13,10,8,12,0,9,5,2] [19] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42552 : Forces 15 137 20 [1,3,19,6,11,15,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step42553 : Forces 15 137 20 [1,3,0,6,11,15,13,10,8,12,19,9,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step42466 : Forces 15 137 19 [1,3,0,6,11,15,13,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step42551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42092 : Forces 15 137 18 [1,3,0,6,11,15,13,10,8,12,0,9,5,2] [] Required := by
  refine advance 7 9 ?_ step42466
  decide +kernel

theorem step40552 : Forces 15 137 17 [1,3,0,6,11,15,13,10,8,12,0,9,5,2] [] Required := by
  refine advance 3 5 ?_ step42092
  decide +kernel

theorem step38669 : Forces 15 137 16 [1,3,0,6,11,15,13,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40552
  decide +kernel

theorem step38670 : Forces 15 137 16 [1,3,0,6,11,0,13,10,8,12,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35753 : Forces 15 137 15 [1,3,0,6,11,0,13,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38668⟩, True.intro⟩, True.intro⟩, step38669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29460 : Forces 15 137 14 [1,3,0,6,11,0,13,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35753
  decide +kernel

theorem step29461 : Forces 15 137 14 [1,3,0,6,11,0,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step18956 : Forces 15 137 13 [1,3,0,6,11,0,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29458⟩, True.intro⟩, True.intro⟩, step29459⟩, step29460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18957 : Forces 15 137 13 [1,3,0,6,11,0,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a4154c8314398834518828c2),(1,p 0x172d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step9926 : Forces 15 137 12 [1,3,0,6,11,0,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18953⟩, True.intro⟩, True.intro⟩, step18954⟩, step18955⟩, True.intro⟩, True.intro⟩, step18956⟩, step18957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18958 : Forces 15 137 13 [1,3,0,6,0,11,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18959 : Forces 15 137 13 [1,3,12,6,0,11,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18960 : Forces 15 137 13 [1,3,0,6,12,11,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29462 : Forces 15 137 14 [1,3,0,6,0,11,12,10,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29463 : Forces 15 137 14 [1,3,13,6,0,11,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29464 : Forces 15 137 14 [1,3,0,6,13,11,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step38671 : Forces 15 137 16 [1,3,0,6,0,11,12,10,8,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38672 : Forces 15 137 16 [1,3,15,6,0,11,12,10,8,13,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38673 : Forces 15 137 16 [1,3,0,6,15,11,12,10,8,13,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38674 : Forces 15 137 16 [1,3,0,6,0,11,12,10,8,13,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35754 : Forces 15 137 15 [1,3,0,6,0,11,12,10,8,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step38671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38672⟩, True.intro⟩, step38673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29465 : Forces 15 137 14 [1,3,0,6,0,11,12,10,8,13,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35754
  decide +kernel

theorem step29466 : Forces 15 137 14 [1,3,0,6,0,11,12,10,8,0,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step18961 : Forces 15 137 13 [1,3,0,6,0,11,12,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29463⟩, True.intro⟩, step29464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29465⟩, step29466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29467 : Forces 15 137 14 [1,3,0,6,0,11,0,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29468 : Forces 15 137 14 [1,3,13,6,0,11,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29469 : Forces 15 137 14 [1,3,0,6,13,11,0,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38675 : Forces 15 137 16 [1,3,0,6,0,11,13,10,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38676 : Forces 15 137 16 [1,3,15,6,0,11,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step42093 : Forces 15 137 18 [1,3,0,6,15,11,13,10,8,12,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42094 : Forces 15 137 18 [1,3,17,6,15,11,13,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42095 : Forces 15 137 18 [1,3,0,6,15,11,13,10,8,12,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step40553 : Forces 15 137 17 [1,3,0,6,15,11,13,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step42093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38677 : Forces 15 137 16 [1,3,0,6,15,11,13,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40553
  decide +kernel

theorem step38678 : Forces 15 137 16 [1,3,0,6,0,11,13,10,8,12,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35755 : Forces 15 137 15 [1,3,0,6,0,11,13,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38676⟩, True.intro⟩, step38677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29470 : Forces 15 137 14 [1,3,0,6,0,11,13,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35755
  decide +kernel

theorem step29471 : Forces 15 137 14 [1,3,0,6,0,11,0,10,8,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18962 : Forces 15 137 13 [1,3,0,6,0,11,0,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29468⟩, True.intro⟩, step29469⟩, True.intro⟩, step29470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18963 : Forces 15 137 13 [1,3,0,6,0,11,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9927 : Forces 15 137 12 [1,3,0,6,0,11,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18959⟩, True.intro⟩, step18960⟩, True.intro⟩, step18961⟩, True.intro⟩, True.intro⟩, step18962⟩, step18963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18964 : Forces 15 137 13 [1,3,0,6,0,0,11,10,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c9a2394834518828c2),(2,p 0x3ab96a48a52089e314824418820c2),(2,p 0x5d529491e314a1c318818c2)] ?_
  decide +kernel

theorem step18965 : Forces 15 137 13 [1,3,12,6,0,0,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18966 : Forces 15 137 13 [1,3,0,6,12,0,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29472 : Forces 15 137 14 [1,3,0,6,0,12,11,10,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29473 : Forces 15 137 14 [1,3,13,6,0,12,11,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29474 : Forces 15 137 14 [1,3,0,6,13,12,11,10,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a40a51c528c34618830c2),(833,p 0x1d5ca524529024418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step29475 : Forces 15 137 14 [1,3,0,6,0,12,11,10,8,13,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29476 : Forces 15 137 14 [1,3,0,6,0,12,11,10,8,0,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step18967 : Forces 15 137 13 [1,3,0,6,0,12,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step29472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29473⟩, True.intro⟩, step29474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29475⟩, step29476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29477 : Forces 15 137 14 [1,3,0,6,0,0,11,10,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29478 : Forces 15 137 14 [1,3,13,6,0,0,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step38679 : Forces 15 137 16 [1,3,0,6,13,0,11,10,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step38680 : Forces 15 137 16 [1,3,15,6,13,0,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step42096 : Forces 15 137 18 [1,3,0,6,13,15,11,10,8,12,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42097 : Forces 15 137 18 [1,3,17,6,13,15,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42098 : Forces 15 137 18 [1,3,0,6,13,15,11,10,8,12,17,9,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step40554 : Forces 15 137 17 [1,3,0,6,13,15,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step42096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38681 : Forces 15 137 16 [1,3,0,6,13,15,11,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40554
  decide +kernel

theorem step38682 : Forces 15 137 16 [1,3,0,6,13,0,11,10,8,12,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step35756 : Forces 15 137 15 [1,3,0,6,13,0,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38680⟩, True.intro⟩, True.intro⟩, step38681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29479 : Forces 15 137 14 [1,3,0,6,13,0,11,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35756
  decide +kernel

theorem step38683 : Forces 15 137 16 [1,3,0,6,0,13,11,10,8,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38684 : Forces 15 137 16 [1,3,15,6,0,13,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step38685 : Forces 15 137 16 [1,3,0,6,15,13,11,10,8,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step38686 : Forces 15 137 16 [1,3,0,6,0,13,11,10,8,12,15,9,5,2] [] Required := by
  refine collision 6 9 10 13 29 ?_
  decide +kernel

theorem step35757 : Forces 15 137 15 [1,3,0,6,0,13,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step38683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38684⟩, True.intro⟩, step38685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29480 : Forces 15 137 14 [1,3,0,6,0,13,11,10,8,12,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35757
  decide +kernel

theorem step29481 : Forces 15 137 14 [1,3,0,6,0,0,11,10,8,12,13,9,5,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step18968 : Forces 15 137 13 [1,3,0,6,0,0,11,10,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step29477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29478⟩, True.intro⟩, step29479⟩, step29480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18969 : Forces 15 137 13 [1,3,0,6,0,0,11,10,8,0,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step9928 : Forces 15 137 12 [1,3,0,6,0,0,11,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18965⟩, True.intro⟩, step18966⟩, step18967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18968⟩, step18969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18970 : Forces 15 137 13 [1,3,0,6,0,0,0,10,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step18971 : Forces 15 137 13 [1,3,12,6,0,0,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18972 : Forces 15 137 13 [1,3,0,6,12,0,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step29482 : Forces 15 137 14 [1,3,0,6,0,12,0,10,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29483 : Forces 15 137 14 [1,3,13,6,0,12,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29484 : Forces 15 137 14 [1,3,0,6,13,12,0,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38687 : Forces 15 137 16 [1,3,0,6,0,12,13,10,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38688 : Forces 15 137 16 [1,3,15,6,0,12,13,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42099 : Forces 15 137 18 [1,3,0,6,15,12,13,10,8,11,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42100 : Forces 15 137 18 [1,3,17,6,15,12,13,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 5 6 10 42 ?_
  decide +kernel

theorem step42101 : Forces 15 137 18 [1,3,0,6,15,12,13,10,8,11,17,9,5,2] [] Required := by
  refine collision 3 6 10 14 33 ?_
  decide +kernel

theorem step40555 : Forces 15 137 17 [1,3,0,6,15,12,13,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38689 : Forces 15 137 16 [1,3,0,6,15,12,13,10,8,11,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40555
  decide +kernel

theorem step38690 : Forces 15 137 16 [1,3,0,6,0,12,13,10,8,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35758 : Forces 15 137 15 [1,3,0,6,0,12,13,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38688⟩, True.intro⟩, step38689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38690⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29485 : Forces 15 137 14 [1,3,0,6,0,12,13,10,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35758
  decide +kernel

theorem step29486 : Forces 15 137 14 [1,3,0,6,0,12,0,10,8,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18973 : Forces 15 137 13 [1,3,0,6,0,12,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29483⟩, True.intro⟩, step29484⟩, True.intro⟩, step29485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29487 : Forces 15 137 14 [1,3,0,6,0,0,12,10,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29488 : Forces 15 137 14 [1,3,13,6,0,0,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29489 : Forces 15 137 14 [1,3,0,6,13,0,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38691 : Forces 15 137 16 [1,3,0,6,0,13,12,10,8,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38692 : Forces 15 137 16 [1,3,15,6,0,13,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step42102 : Forces 15 137 18 [1,3,0,6,15,13,12,10,8,11,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42103 : Forces 15 137 18 [1,3,17,6,15,13,12,10,8,11,0,9,5,2] [] Required := by
  refine collision 1 5 6 10 41 ?_
  decide +kernel

theorem step42104 : Forces 15 137 18 [1,3,0,6,15,13,12,10,8,11,17,9,5,2] [] Required := by
  refine collision 4 6 9 11 28 ?_
  decide +kernel

theorem step40556 : Forces 15 137 17 [1,3,0,6,15,13,12,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step42102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38693 : Forces 15 137 16 [1,3,0,6,15,13,12,10,8,11,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40556
  decide +kernel

theorem step38694 : Forces 15 137 16 [1,3,0,6,0,13,12,10,8,11,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35759 : Forces 15 137 15 [1,3,0,6,0,13,12,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38692⟩, True.intro⟩, step38693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29490 : Forces 15 137 14 [1,3,0,6,0,13,12,10,8,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35759
  decide +kernel

theorem step29491 : Forces 15 137 14 [1,3,0,6,0,0,12,10,8,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18974 : Forces 15 137 13 [1,3,0,6,0,0,12,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step29487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29488⟩, True.intro⟩, step29489⟩, step29490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18975 : Forces 15 137 13 [1,3,0,6,0,0,0,10,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step9929 : Forces 15 137 12 [1,3,0,6,0,0,0,10,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18971⟩, True.intro⟩, step18972⟩, step18973⟩, step18974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9930 : Forces 15 137 12 [1,3,0,6,0,0,0,10,8,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a62922d482a9a2394834518828c2),(1,p 0x2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step4527 : Forces 15 137 11 [1,3,0,6,0,0,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step9924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9925⟩, True.intro⟩, step9926⟩, step9927⟩, step9928⟩, True.intro⟩, True.intro⟩, step9929⟩, step9930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9931 : Forces 15 137 12 [1,3,0,6,0,0,0,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa9a2394834518828c2),(2,p 0xe96b50b5a4aa689e314824418820c2),(2,p 0x2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step9932 : Forces 15 137 12 [1,3,11,6,0,0,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step9933 : Forces 15 137 12 [1,3,0,6,11,0,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 10003 [(167,p 0x74e5a872d25d5549314418834618830c2),(500,p 0x74e5a862d25d54c8314398834518828c2),(333,p 0x74c5a85ad255544731439882c518828c2),(167,p 0x89e318c)] ?_
  decide +kernel

theorem step18976 : Forces 15 137 13 [1,3,0,6,0,11,0,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18977 : Forces 15 137 13 [1,3,12,6,0,11,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18978 : Forces 15 137 13 [1,3,0,6,12,11,0,0,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29492 : Forces 15 137 14 [1,3,0,6,0,11,12,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29493 : Forces 15 137 14 [1,3,13,6,0,11,12,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29494 : Forces 15 137 14 [1,3,0,6,13,11,12,0,8,10,0,9,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step38695 : Forces 15 137 16 [1,3,0,6,0,11,12,13,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38696 : Forces 15 137 16 [1,3,15,6,0,11,12,13,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step38697 : Forces 15 137 16 [1,3,0,6,15,11,12,13,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38698 : Forces 15 137 16 [1,3,0,6,0,11,12,13,8,10,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35760 : Forces 15 137 15 [1,3,0,6,0,11,12,13,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38696⟩, True.intro⟩, step38697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29495 : Forces 15 137 14 [1,3,0,6,0,11,12,13,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35760
  decide +kernel

theorem step29496 : Forces 15 137 14 [1,3,0,6,0,11,12,0,8,10,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step18979 : Forces 15 137 13 [1,3,0,6,0,11,12,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29493⟩, True.intro⟩, step29494⟩, True.intro⟩, True.intro⟩, step29495⟩, True.intro⟩, True.intro⟩, step29496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29497 : Forces 15 137 14 [1,3,0,6,0,11,0,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29498 : Forces 15 137 14 [1,3,13,6,0,11,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29499 : Forces 15 137 14 [1,3,0,6,13,11,0,12,8,10,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38699 : Forces 15 137 16 [1,3,0,6,0,11,13,12,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38700 : Forces 15 137 16 [1,3,15,6,0,11,13,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step42105 : Forces 15 137 18 [1,3,0,6,15,11,13,12,8,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42106 : Forces 15 137 18 [1,3,17,6,15,11,13,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42107 : Forces 15 137 18 [1,3,0,6,15,11,13,12,8,10,17,9,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step40557 : Forces 15 137 17 [1,3,0,6,15,11,13,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38701 : Forces 15 137 16 [1,3,0,6,15,11,13,12,8,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40557
  decide +kernel

theorem step38702 : Forces 15 137 16 [1,3,0,6,0,11,13,12,8,10,15,9,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step35761 : Forces 15 137 15 [1,3,0,6,0,11,13,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38700⟩, True.intro⟩, step38701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29500 : Forces 15 137 14 [1,3,0,6,0,11,13,12,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35761
  decide +kernel

theorem step29501 : Forces 15 137 14 [1,3,0,6,0,11,0,12,8,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18980 : Forces 15 137 13 [1,3,0,6,0,11,0,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29498⟩, True.intro⟩, step29499⟩, True.intro⟩, step29500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18981 : Forces 15 137 13 [1,3,0,6,0,11,0,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9934 : Forces 15 137 12 [1,3,0,6,0,11,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18977⟩, True.intro⟩, step18978⟩, True.intro⟩, step18979⟩, step18980⟩, True.intro⟩, True.intro⟩, step18981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18982 : Forces 15 137 13 [1,3,0,6,0,0,11,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step18983 : Forces 15 137 13 [1,3,12,6,0,0,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18984 : Forces 15 137 13 [1,3,0,6,12,0,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29502 : Forces 15 137 14 [1,3,0,6,0,12,11,0,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29503 : Forces 15 137 14 [1,3,13,6,0,12,11,0,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29504 : Forces 15 137 14 [1,3,0,6,13,12,11,0,8,10,0,9,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step38703 : Forces 15 137 16 [1,3,0,6,0,12,11,13,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38704 : Forces 15 137 16 [1,3,15,6,0,12,11,13,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step38705 : Forces 15 137 16 [1,3,0,6,15,12,11,13,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38706 : Forces 15 137 16 [1,3,0,6,0,12,11,13,8,10,15,9,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step35762 : Forces 15 137 15 [1,3,0,6,0,12,11,13,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38704⟩, True.intro⟩, step38705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29505 : Forces 15 137 14 [1,3,0,6,0,12,11,13,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35762
  decide +kernel

theorem step29506 : Forces 15 137 14 [1,3,0,6,0,12,11,0,8,10,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step18985 : Forces 15 137 13 [1,3,0,6,0,12,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29503⟩, True.intro⟩, step29504⟩, True.intro⟩, True.intro⟩, step29505⟩, True.intro⟩, True.intro⟩, step29506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29507 : Forces 15 137 14 [1,3,0,6,0,0,11,12,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29508 : Forces 15 137 14 [1,3,13,6,0,0,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29509 : Forces 15 137 14 [1,3,0,6,13,0,11,12,8,10,0,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x74e5a862d24c731439882c518828c2),(370,p 0x74c5a85ad24c731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step38707 : Forces 15 137 16 [1,3,0,6,0,13,11,12,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38708 : Forces 15 137 16 [1,3,15,6,0,13,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step42108 : Forces 15 137 18 [1,3,0,6,15,13,11,12,8,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42109 : Forces 15 137 18 [1,3,17,6,15,13,11,12,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step42110 : Forces 15 137 18 [1,3,0,6,15,13,11,12,8,10,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step40558 : Forces 15 137 17 [1,3,0,6,15,13,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38709 : Forces 15 137 16 [1,3,0,6,15,13,11,12,8,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40558
  decide +kernel

theorem step38710 : Forces 15 137 16 [1,3,0,6,0,13,11,12,8,10,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35763 : Forces 15 137 15 [1,3,0,6,0,13,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38708⟩, True.intro⟩, step38709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29510 : Forces 15 137 14 [1,3,0,6,0,13,11,12,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35763
  decide +kernel

theorem step29511 : Forces 15 137 14 [1,3,0,6,0,0,11,12,8,10,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step18986 : Forces 15 137 13 [1,3,0,6,0,0,11,12,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29508⟩, True.intro⟩, step29509⟩, step29510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18987 : Forces 15 137 13 [1,3,0,6,0,0,11,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step9935 : Forces 15 137 12 [1,3,0,6,0,0,11,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18983⟩, True.intro⟩, step18984⟩, step18985⟩, True.intro⟩, step18986⟩, True.intro⟩, True.intro⟩, step18987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18988 : Forces 15 137 13 [1,3,0,6,0,0,0,11,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step18989 : Forces 15 137 13 [1,3,12,6,0,0,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step18990 : Forces 15 137 13 [1,3,0,6,12,0,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29512 : Forces 15 137 14 [1,3,0,6,0,12,0,11,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29513 : Forces 15 137 14 [1,3,13,6,0,12,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29514 : Forces 15 137 14 [1,3,0,6,13,12,0,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step38711 : Forces 15 137 16 [1,3,0,6,0,12,13,11,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38712 : Forces 15 137 16 [1,3,15,6,0,12,13,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step42111 : Forces 15 137 18 [1,3,0,6,15,12,13,11,8,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42112 : Forces 15 137 18 [1,3,17,6,15,12,13,11,8,10,0,9,5,2] [] Required := by
  refine collision 0 5 6 10 42 ?_
  decide +kernel

theorem step42113 : Forces 15 137 18 [1,3,0,6,15,12,13,11,8,10,17,9,5,2] [] Required := by
  refine collision 3 6 10 14 33 ?_
  decide +kernel

theorem step40559 : Forces 15 137 17 [1,3,0,6,15,12,13,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38713 : Forces 15 137 16 [1,3,0,6,15,12,13,11,8,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40559
  decide +kernel

theorem step38714 : Forces 15 137 16 [1,3,0,6,0,12,13,11,8,10,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35764 : Forces 15 137 15 [1,3,0,6,0,12,13,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38712⟩, True.intro⟩, step38713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29515 : Forces 15 137 14 [1,3,0,6,0,12,13,11,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35764
  decide +kernel

theorem step29516 : Forces 15 137 14 [1,3,0,6,0,12,0,11,8,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18991 : Forces 15 137 13 [1,3,0,6,0,12,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29513⟩, True.intro⟩, step29514⟩, True.intro⟩, step29515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29517 : Forces 15 137 14 [1,3,0,6,0,0,12,11,8,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29518 : Forces 15 137 14 [1,3,13,6,0,0,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29519 : Forces 15 137 14 [1,3,0,6,13,0,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step38715 : Forces 15 137 16 [1,3,0,6,0,13,12,11,8,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38716 : Forces 15 137 16 [1,3,15,6,0,13,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step42114 : Forces 15 137 18 [1,3,0,6,15,13,12,11,8,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42115 : Forces 15 137 18 [1,3,17,6,15,13,12,11,8,10,0,9,5,2] [] Required := by
  refine collision 1 5 6 10 41 ?_
  decide +kernel

theorem step42116 : Forces 15 137 18 [1,3,0,6,15,13,12,11,8,10,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step40560 : Forces 15 137 17 [1,3,0,6,15,13,12,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38717 : Forces 15 137 16 [1,3,0,6,15,13,12,11,8,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40560
  decide +kernel

theorem step38718 : Forces 15 137 16 [1,3,0,6,0,13,12,11,8,10,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step35765 : Forces 15 137 15 [1,3,0,6,0,13,12,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38716⟩, True.intro⟩, step38717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29520 : Forces 15 137 14 [1,3,0,6,0,13,12,11,8,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35765
  decide +kernel

theorem step29521 : Forces 15 137 14 [1,3,0,6,0,0,12,11,8,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step18992 : Forces 15 137 13 [1,3,0,6,0,0,12,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step29517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29518⟩, True.intro⟩, step29519⟩, step29520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18993 : Forces 15 137 13 [1,3,0,6,0,0,0,11,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step9936 : Forces 15 137 12 [1,3,0,6,0,0,0,11,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18989⟩, True.intro⟩, step18990⟩, step18991⟩, step18992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9937 : Forces 15 137 12 [1,3,0,6,0,0,0,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step4528 : Forces 15 137 11 [1,3,0,6,0,0,0,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step9931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9932⟩, True.intro⟩, step9933⟩, step9934⟩, step9935⟩, step9936⟩, True.intro⟩, True.intro⟩, step9937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4529 : Forces 15 137 11 [1,3,0,6,0,0,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x74c524baa9a2394834518828c2),(1,p 0x5cb524aa689e314824418820c2)] ?_
  decide +kernel

theorem step2220 : Forces 15 137 10 [1,3,0,6,0,0,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa9a2394834518828c2),(2,p 0x75d2d6a2eaa689e314824418820c2),(2,p 0x74b5acaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step2221 : Forces 15 137 10 [1,3,9,6,0,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d54d11ca40c51852882942),(2,p 0x75d2d6a2eaa689e3148),(2,p 0x74b5acaa689e314a)] ?_
  decide +kernel

theorem step2222 : Forces 15 137 10 [1,3,0,6,9,0,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3ae9cb5195d54c8314398834518828c2),(434,p 0x74b5acaa689e318a1c318818c2)] ?_
  decide +kernel

end Pure15L137
