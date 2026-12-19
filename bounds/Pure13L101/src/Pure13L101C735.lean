import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121538 : Forces 13 101 11 [1,6,0,8,9,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step121539 : Forces 13 101 11 [1,6,10,8,9,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step193838 : Forces 13 101 12 [1,6,0,8,9,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step193839 : Forces 13 101 12 [1,6,11,8,9,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step282459 : Forces 13 101 13 [1,6,0,8,9,10,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282460 : Forces 13 101 13 [1,6,12,8,9,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282461 : Forces 13 101 13 [1,6,0,8,9,10,11,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282462 : Forces 13 101 13 [1,6,0,8,9,10,11,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193840 : Forces 13 101 12 [1,6,0,8,9,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282461⟩, step282462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282463 : Forces 13 101 13 [1,6,0,8,9,10,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282464 : Forces 13 101 13 [1,6,12,8,9,10,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282465 : Forces 13 101 13 [1,6,0,8,9,10,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282466 : Forces 13 101 13 [1,6,0,8,9,10,0,4,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193841 : Forces 13 101 12 [1,6,0,8,9,10,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282465⟩, True.intro⟩, True.intro⟩, step282466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282467 : Forces 13 101 13 [1,6,0,8,9,10,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step282468 : Forces 13 101 13 [1,6,12,8,9,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282469 : Forces 13 101 13 [1,6,0,8,9,10,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step282470 : Forces 13 101 13 [1,6,0,8,9,10,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193842 : Forces 13 101 12 [1,6,0,8,9,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282469⟩, True.intro⟩, step282470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121540 : Forces 13 101 11 [1,6,0,8,9,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193840⟩, True.intro⟩, step193841⟩, step193842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193843 : Forces 13 101 12 [1,6,0,8,9,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step193844 : Forces 13 101 12 [1,6,11,8,9,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step282471 : Forces 13 101 13 [1,6,0,8,9,11,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282472 : Forces 13 101 13 [1,6,12,8,9,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step365172 : Forces 13 101 14 [1,6,0,8,9,11,10,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365173 : Forces 13 101 14 [1,6,13,8,9,11,10,4,12,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365174 : Forces 13 101 14 [1,6,0,8,9,11,10,4,12,13,2,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step282473 : Forces 13 101 13 [1,6,0,8,9,11,10,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282474 : Forces 13 101 13 [1,6,0,8,9,11,10,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193845 : Forces 13 101 12 [1,6,0,8,9,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282473⟩, step282474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282475 : Forces 13 101 13 [1,6,0,8,9,0,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365175 : Forces 13 101 14 [1,6,12,8,9,0,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step365176 : Forces 13 101 14 [1,6,12,8,9,13,10,4,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step365177 : Forces 13 101 14 [1,6,12,8,9,0,10,4,11,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282476 : Forces 13 101 13 [1,6,12,8,9,0,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365178 : Forces 13 101 14 [1,6,0,8,9,12,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365179 : Forces 13 101 14 [1,6,13,8,9,12,10,4,11,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365180 : Forces 13 101 14 [1,6,0,8,9,12,10,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282477 : Forces 13 101 13 [1,6,0,8,9,12,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282478 : Forces 13 101 13 [1,6,0,8,9,0,10,4,11,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193846 : Forces 13 101 12 [1,6,0,8,9,0,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282476⟩, True.intro⟩, True.intro⟩, step282477⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282479 : Forces 13 101 13 [1,6,0,8,9,0,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step282480 : Forces 13 101 13 [1,6,12,8,9,0,10,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step435818 : Forces 13 101 16 [1,6,0,8,9,12,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435819 : Forces 13 101 16 [1,6,15,8,9,12,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435820 : Forces 13 101 16 [1,6,0,8,9,12,10,4,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step412195 : Forces 13 101 15 [1,6,0,8,9,12,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365181 : Forces 13 101 14 [1,6,0,8,9,12,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412195
  decide +kernel

theorem step282481 : Forces 13 101 13 [1,6,0,8,9,12,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365181
  decide +kernel

theorem step282482 : Forces 13 101 13 [1,6,0,8,9,0,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193847 : Forces 13 101 12 [1,6,0,8,9,0,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282480⟩, True.intro⟩, True.intro⟩, step282481⟩, True.intro⟩, True.intro⟩, step282482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121541 : Forces 13 101 11 [1,6,0,8,9,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193844⟩, True.intro⟩, True.intro⟩, step193845⟩, True.intro⟩, True.intro⟩, step193846⟩, step193847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193848 : Forces 13 101 12 [1,6,0,8,9,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step193849 : Forces 13 101 12 [1,6,11,8,9,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step282483 : Forces 13 101 13 [1,6,0,8,9,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282484 : Forces 13 101 13 [1,6,12,8,9,11,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step365182 : Forces 13 101 14 [1,6,0,8,9,11,12,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365183 : Forces 13 101 14 [1,6,13,8,9,11,12,4,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365184 : Forces 13 101 14 [1,6,0,8,9,11,12,4,10,13,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282485 : Forces 13 101 13 [1,6,0,8,9,11,12,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282486 : Forces 13 101 13 [1,6,0,8,9,11,0,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193850 : Forces 13 101 12 [1,6,0,8,9,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282485⟩, True.intro⟩, True.intro⟩, step282486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282487 : Forces 13 101 13 [1,6,0,8,9,0,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365185 : Forces 13 101 14 [1,6,12,8,9,0,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step445766 : Forces 13 101 17 [1,6,12,8,9,13,11,4,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step445767 : Forces 13 101 17 [1,6,12,8,9,13,11,4,10,16,2,3] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step435821 : Forces 13 101 16 [1,6,12,8,9,13,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step445766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412196 : Forces 13 101 15 [1,6,12,8,9,13,11,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step435821
  decide +kernel

theorem step365186 : Forces 13 101 14 [1,6,12,8,9,13,11,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412196
  decide +kernel

theorem step365187 : Forces 13 101 14 [1,6,12,8,9,0,11,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282488 : Forces 13 101 13 [1,6,12,8,9,0,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365188 : Forces 13 101 14 [1,6,0,8,9,12,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365189 : Forces 13 101 14 [1,6,13,8,9,12,11,4,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step365190 : Forces 13 101 14 [1,6,0,8,9,12,11,4,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282489 : Forces 13 101 13 [1,6,0,8,9,12,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282490 : Forces 13 101 13 [1,6,0,8,9,0,11,4,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193851 : Forces 13 101 12 [1,6,0,8,9,0,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282488⟩, True.intro⟩, True.intro⟩, step282489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193852 : Forces 13 101 12 [1,6,0,8,9,0,0,4,10,11,2,3] [] Required := by
  refine priced 8 [(1,p 0x1344731431882c418820c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step121542 : Forces 13 101 11 [1,6,0,8,9,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193849⟩, True.intro⟩, True.intro⟩, step193850⟩, step193851⟩, True.intro⟩, True.intro⟩, step193852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193853 : Forces 13 101 12 [1,6,0,8,9,0,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step193854 : Forces 13 101 12 [1,6,11,8,9,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step365191 : Forces 13 101 14 [1,6,0,8,9,11,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365192 : Forces 13 101 14 [1,6,13,8,9,11,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step365193 : Forces 13 101 14 [1,6,0,8,9,11,13,4,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step365194 : Forces 13 101 14 [1,6,0,8,9,11,0,4,13,10,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282491 : Forces 13 101 13 [1,6,0,8,9,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365193⟩, True.intro⟩, step365194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193855 : Forces 13 101 12 [1,6,0,8,9,11,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282491
  decide +kernel

theorem step193856 : Forces 13 101 12 [1,6,0,8,9,0,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step193857 : Forces 13 101 12 [1,6,0,8,9,0,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121543 : Forces 13 101 11 [1,6,0,8,9,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step193853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193854⟩, True.intro⟩, True.intro⟩, step193855⟩, step193856⟩, True.intro⟩, step193857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66358 : Forces 13 101 10 [1,6,0,8,9,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121539⟩, True.intro⟩, True.intro⟩, step121540⟩, step121541⟩, True.intro⟩, step121542⟩, step121543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121544 : Forces 13 101 11 [1,6,0,8,0,9,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step193858 : Forces 13 101 12 [1,6,10,8,0,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step282492 : Forces 13 101 13 [1,6,10,8,11,9,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282493 : Forces 13 101 13 [1,6,10,8,11,9,12,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282494 : Forces 13 101 13 [1,6,10,8,11,9,0,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step282495 : Forces 13 101 13 [1,6,10,8,11,9,0,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193859 : Forces 13 101 12 [1,6,10,8,11,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282493⟩, True.intro⟩, step282494⟩, step282495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193860 : Forces 13 101 12 [1,6,10,8,0,9,11,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step282496 : Forces 13 101 13 [1,6,10,8,0,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365195 : Forces 13 101 14 [1,6,10,8,12,9,0,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365196 : Forces 13 101 14 [1,6,10,8,12,9,13,4,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365197 : Forces 13 101 14 [1,6,10,8,12,9,0,4,11,13,2,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step282497 : Forces 13 101 13 [1,6,10,8,12,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365196⟩, True.intro⟩, True.intro⟩, step365197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282498 : Forces 13 101 13 [1,6,10,8,0,9,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282499 : Forces 13 101 13 [1,6,10,8,0,9,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193861 : Forces 13 101 12 [1,6,10,8,0,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282497⟩, True.intro⟩, step282498⟩, True.intro⟩, True.intro⟩, step282499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193862 : Forces 13 101 12 [1,6,10,8,0,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121545 : Forces 13 101 11 [1,6,10,8,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193859⟩, True.intro⟩, step193860⟩, True.intro⟩, step193861⟩, step193862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193863 : Forces 13 101 12 [1,6,0,8,10,9,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step193864 : Forces 13 101 12 [1,6,11,8,10,9,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step282500 : Forces 13 101 13 [1,6,0,8,10,9,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282501 : Forces 13 101 13 [1,6,12,8,10,9,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step282502 : Forces 13 101 13 [1,6,0,8,10,9,11,4,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step365198 : Forces 13 101 14 [1,6,0,8,10,9,11,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step365199 : Forces 13 101 14 [1,6,13,8,10,9,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step365200 : Forces 13 101 14 [1,6,0,8,10,9,11,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step282503 : Forces 13 101 13 [1,6,0,8,10,9,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193865 : Forces 13 101 12 [1,6,0,8,10,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282502⟩, step282503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282504 : Forces 13 101 13 [1,6,0,8,10,9,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282505 : Forces 13 101 13 [1,6,12,8,10,9,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282506 : Forces 13 101 13 [1,6,0,8,10,9,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282507 : Forces 13 101 13 [1,6,0,8,10,9,0,4,11,12,2,3] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step193866 : Forces 13 101 12 [1,6,0,8,10,9,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282506⟩, True.intro⟩, True.intro⟩, step282507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282508 : Forces 13 101 13 [1,6,0,8,10,9,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step282509 : Forces 13 101 13 [1,6,12,8,10,9,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282510 : Forces 13 101 13 [1,6,0,8,10,9,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step282511 : Forces 13 101 13 [1,6,0,8,10,9,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193867 : Forces 13 101 12 [1,6,0,8,10,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282510⟩, True.intro⟩, step282511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121546 : Forces 13 101 11 [1,6,0,8,10,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193865⟩, True.intro⟩, step193866⟩, step193867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193868 : Forces 13 101 12 [1,6,0,8,0,9,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step193869 : Forces 13 101 12 [1,6,11,8,0,9,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step193870 : Forces 13 101 12 [1,6,0,8,11,9,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step282512 : Forces 13 101 13 [1,6,0,8,0,9,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282513 : Forces 13 101 13 [1,6,12,8,0,9,10,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365201 : Forces 13 101 14 [1,6,0,8,12,9,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365202 : Forces 13 101 14 [1,6,13,8,12,9,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step365203 : Forces 13 101 14 [1,6,0,8,12,9,10,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282514 : Forces 13 101 13 [1,6,0,8,12,9,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282515 : Forces 13 101 13 [1,6,0,8,0,9,10,4,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step193871 : Forces 13 101 12 [1,6,0,8,0,9,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282513⟩, True.intro⟩, step282514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282516 : Forces 13 101 13 [1,6,0,8,0,9,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step282517 : Forces 13 101 13 [1,6,12,8,0,9,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step435822 : Forces 13 101 16 [1,6,0,8,12,9,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435823 : Forces 13 101 16 [1,6,15,8,12,9,10,4,0,11,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step435824 : Forces 13 101 16 [1,6,0,8,12,9,10,4,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step412197 : Forces 13 101 15 [1,6,0,8,12,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365204 : Forces 13 101 14 [1,6,0,8,12,9,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412197
  decide +kernel

theorem step282518 : Forces 13 101 13 [1,6,0,8,12,9,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365204
  decide +kernel

theorem step282519 : Forces 13 101 13 [1,6,0,8,0,9,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step193872 : Forces 13 101 12 [1,6,0,8,0,9,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282517⟩, True.intro⟩, step282518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121547 : Forces 13 101 11 [1,6,0,8,0,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193869⟩, True.intro⟩, step193870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193871⟩, step193872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193873 : Forces 13 101 12 [1,6,0,8,0,9,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step282520 : Forces 13 101 13 [1,6,11,8,0,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365205 : Forces 13 101 14 [1,6,11,8,12,9,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365206 : Forces 13 101 14 [1,6,11,8,12,9,13,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365207 : Forces 13 101 14 [1,6,11,8,12,9,0,4,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282521 : Forces 13 101 13 [1,6,11,8,12,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365206⟩, True.intro⟩, True.intro⟩, step365207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282522 : Forces 13 101 13 [1,6,11,8,0,9,12,4,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step282523 : Forces 13 101 13 [1,6,11,8,0,9,0,4,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193874 : Forces 13 101 12 [1,6,11,8,0,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282521⟩, True.intro⟩, step282522⟩, True.intro⟩, True.intro⟩, step282523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282524 : Forces 13 101 13 [1,6,0,8,11,9,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282525 : Forces 13 101 13 [1,6,12,8,11,9,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step365208 : Forces 13 101 14 [1,6,0,8,11,9,12,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365209 : Forces 13 101 14 [1,6,13,8,11,9,12,4,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step365210 : Forces 13 101 14 [1,6,0,8,11,9,12,4,10,13,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282526 : Forces 13 101 13 [1,6,0,8,11,9,12,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282527 : Forces 13 101 13 [1,6,0,8,11,9,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step193875 : Forces 13 101 12 [1,6,0,8,11,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282526⟩, True.intro⟩, True.intro⟩, step282527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282528 : Forces 13 101 13 [1,6,0,8,0,9,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282529 : Forces 13 101 13 [1,6,12,8,0,9,11,4,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step282530 : Forces 13 101 13 [1,6,0,8,12,9,11,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step282531 : Forces 13 101 13 [1,6,0,8,0,9,11,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step193876 : Forces 13 101 12 [1,6,0,8,0,9,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282529⟩, True.intro⟩, step282530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193877 : Forces 13 101 12 [1,6,0,8,0,9,0,4,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step121548 : Forces 13 101 11 [1,6,0,8,0,9,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193874⟩, True.intro⟩, step193875⟩, True.intro⟩, step193876⟩, True.intro⟩, True.intro⟩, step193877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193878 : Forces 13 101 12 [1,6,0,8,0,9,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365211 : Forces 13 101 14 [1,6,11,8,0,9,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step412198 : Forces 13 101 15 [1,6,11,8,13,9,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412199 : Forces 13 101 15 [1,6,11,8,13,9,14,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412200 : Forces 13 101 15 [1,6,11,8,13,9,0,4,14,10,2,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step365212 : Forces 13 101 14 [1,6,11,8,13,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412199⟩, True.intro⟩, step412200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365213 : Forces 13 101 14 [1,6,11,8,0,9,13,4,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365214 : Forces 13 101 14 [1,6,11,8,0,9,0,4,13,10,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step282532 : Forces 13 101 13 [1,6,11,8,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365212⟩, True.intro⟩, step365213⟩, True.intro⟩, step365214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193879 : Forces 13 101 12 [1,6,11,8,0,9,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282532
  decide +kernel

theorem step365215 : Forces 13 101 14 [1,6,0,8,11,9,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365216 : Forces 13 101 14 [1,6,13,8,11,9,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step412201 : Forces 13 101 15 [1,6,0,8,11,9,13,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412202 : Forces 13 101 15 [1,6,14,8,11,9,13,4,0,10,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step412203 : Forces 13 101 15 [1,6,0,8,11,9,13,4,14,10,2,3] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step365217 : Forces 13 101 14 [1,6,0,8,11,9,13,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365218 : Forces 13 101 14 [1,6,0,8,11,9,0,4,13,10,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282533 : Forces 13 101 13 [1,6,0,8,11,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365217⟩, True.intro⟩, step365218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193880 : Forces 13 101 12 [1,6,0,8,11,9,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282533
  decide +kernel

theorem step193881 : Forces 13 101 12 [1,6,0,8,0,9,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step193882 : Forces 13 101 12 [1,6,0,8,0,9,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121549 : Forces 13 101 11 [1,6,0,8,0,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step193878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193879⟩, True.intro⟩, step193880⟩, True.intro⟩, step193881⟩, True.intro⟩, step193882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66359 : Forces 13 101 10 [1,6,0,8,0,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121545⟩, True.intro⟩, step121546⟩, True.intro⟩, step121547⟩, True.intro⟩, step121548⟩, step121549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121550 : Forces 13 101 11 [1,6,0,8,0,0,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step193883 : Forces 13 101 12 [1,6,10,8,0,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step282534 : Forces 13 101 13 [1,6,10,8,11,0,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step282535 : Forces 13 101 13 [1,6,10,8,11,12,9,4,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step282536 : Forces 13 101 13 [1,6,10,8,11,0,9,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step282537 : Forces 13 101 13 [1,6,10,8,11,0,9,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step193884 : Forces 13 101 12 [1,6,10,8,11,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282535⟩, True.intro⟩, True.intro⟩, step282536⟩, step282537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193885 : Forces 13 101 12 [1,6,10,8,0,11,9,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step193886 : Forces 13 101 12 [1,6,10,8,0,0,9,4,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step193887 : Forces 13 101 12 [1,6,10,8,0,0,9,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121551 : Forces 13 101 11 [1,6,10,8,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193884⟩, step193885⟩, True.intro⟩, True.intro⟩, step193886⟩, step193887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193888 : Forces 13 101 12 [1,6,0,8,10,0,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step193889 : Forces 13 101 12 [1,6,11,8,10,0,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step282538 : Forces 13 101 13 [1,6,0,8,10,11,9,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282539 : Forces 13 101 13 [1,6,12,8,10,11,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step412204 : Forces 13 101 15 [1,6,0,8,10,11,9,4,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412205 : Forces 13 101 15 [1,6,14,8,10,11,9,4,12,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step412206 : Forces 13 101 15 [1,6,0,8,10,11,9,4,12,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step365219 : Forces 13 101 14 [1,6,0,8,10,11,9,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step412204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282540 : Forces 13 101 13 [1,6,0,8,10,11,9,4,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365219
  decide +kernel

theorem step435825 : Forces 13 101 16 [1,6,0,8,10,11,9,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435826 : Forces 13 101 16 [1,6,15,8,10,11,9,4,0,12,2,3] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step435827 : Forces 13 101 16 [1,6,0,8,10,11,9,4,15,12,2,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step412207 : Forces 13 101 15 [1,6,0,8,10,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step435825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365220 : Forces 13 101 14 [1,6,0,8,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412207
  decide +kernel

theorem step282541 : Forces 13 101 13 [1,6,0,8,10,11,9,4,0,12,2,3] [] Required := by
  refine advance 6 8 ?_ step365220
  decide +kernel

theorem step193890 : Forces 13 101 12 [1,6,0,8,10,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282540⟩, step282541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282542 : Forces 13 101 13 [1,6,0,8,10,0,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282543 : Forces 13 101 13 [1,6,12,8,10,0,9,4,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step412208 : Forces 13 101 15 [1,6,0,8,10,12,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412209 : Forces 13 101 15 [1,6,14,8,10,12,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step412210 : Forces 13 101 15 [1,6,0,8,10,12,9,4,11,14,2,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step365221 : Forces 13 101 14 [1,6,0,8,10,12,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282544 : Forces 13 101 13 [1,6,0,8,10,12,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365221
  decide +kernel

theorem step282545 : Forces 13 101 13 [1,6,0,8,10,0,9,4,11,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193891 : Forces 13 101 12 [1,6,0,8,10,0,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282543⟩, True.intro⟩, True.intro⟩, step282544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193892 : Forces 13 101 12 [1,6,0,8,10,0,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121552 : Forces 13 101 11 [1,6,0,8,10,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193889⟩, True.intro⟩, True.intro⟩, step193890⟩, True.intro⟩, True.intro⟩, step193891⟩, step193892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193893 : Forces 13 101 12 [1,6,0,8,0,10,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step193894 : Forces 13 101 12 [1,6,11,8,0,10,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step193895 : Forces 13 101 12 [1,6,0,8,11,10,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step282546 : Forces 13 101 13 [1,6,0,8,0,10,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282547 : Forces 13 101 13 [1,6,12,8,0,10,9,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step412211 : Forces 13 101 15 [1,6,0,8,12,10,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412212 : Forces 13 101 15 [1,6,14,8,12,10,9,4,11,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step412213 : Forces 13 101 15 [1,6,0,8,12,10,9,4,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365222 : Forces 13 101 14 [1,6,0,8,12,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282548 : Forces 13 101 13 [1,6,0,8,12,10,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365222
  decide +kernel

theorem step282549 : Forces 13 101 13 [1,6,0,8,0,10,9,4,11,12,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step193896 : Forces 13 101 12 [1,6,0,8,0,10,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282547⟩, True.intro⟩, step282548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193897 : Forces 13 101 12 [1,6,0,8,0,10,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121553 : Forces 13 101 11 [1,6,0,8,0,10,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step193893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193894⟩, True.intro⟩, step193895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193896⟩, step193897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193898 : Forces 13 101 12 [1,6,0,8,0,0,9,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step282550 : Forces 13 101 13 [1,6,11,8,0,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step435828 : Forces 13 101 16 [1,6,11,8,12,0,9,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step435829 : Forces 13 101 16 [1,6,11,8,12,15,9,4,10,0,2,3] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step435830 : Forces 13 101 16 [1,6,11,8,12,0,9,4,10,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step412214 : Forces 13 101 15 [1,6,11,8,12,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step435828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365223 : Forces 13 101 14 [1,6,11,8,12,0,9,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412214
  decide +kernel

theorem step282551 : Forces 13 101 13 [1,6,11,8,12,0,9,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365223
  decide +kernel

theorem step282552 : Forces 13 101 13 [1,6,11,8,0,12,9,4,10,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step282553 : Forces 13 101 13 [1,6,11,8,0,0,9,4,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step193899 : Forces 13 101 12 [1,6,11,8,0,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282551⟩, step282552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282554 : Forces 13 101 13 [1,6,0,8,11,0,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step282555 : Forces 13 101 13 [1,6,12,8,11,0,9,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282556 : Forces 13 101 13 [1,6,0,8,11,12,9,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step282557 : Forces 13 101 13 [1,6,0,8,11,0,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step193900 : Forces 13 101 12 [1,6,0,8,11,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282555⟩, True.intro⟩, True.intro⟩, step282556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282558 : Forces 13 101 13 [1,6,0,8,0,11,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282559 : Forces 13 101 13 [1,6,12,8,0,11,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step282560 : Forces 13 101 13 [1,6,0,8,12,11,9,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step282561 : Forces 13 101 13 [1,6,0,8,0,11,9,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step193901 : Forces 13 101 12 [1,6,0,8,0,11,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282559⟩, True.intro⟩, step282560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193902 : Forces 13 101 12 [1,6,0,8,0,0,9,4,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121554 : Forces 13 101 11 [1,6,0,8,0,0,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step193898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193899⟩, True.intro⟩, step193900⟩, step193901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121555 : Forces 13 101 11 [1,6,0,8,0,0,9,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step66360 : Forces 13 101 10 [1,6,0,8,0,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121551⟩, True.intro⟩, step121552⟩, step121553⟩, True.intro⟩, True.intro⟩, step121554⟩, step121555⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
