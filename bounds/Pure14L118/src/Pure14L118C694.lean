import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36328 : Forces 14 118 11 [1,4,0,0,0,7,0,0,3,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step36329 : Forces 14 118 11 [1,4,10,0,0,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step68861 : Forces 14 118 12 [1,4,0,10,0,7,0,0,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68862 : Forces 14 118 12 [1,4,11,10,0,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115225 : Forces 14 118 13 [1,4,0,10,11,7,0,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115226 : Forces 14 118 13 [1,4,12,10,11,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151357 : Forces 14 118 14 [1,4,0,10,11,7,12,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151358 : Forces 14 118 14 [1,4,13,10,11,7,12,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151359 : Forces 14 118 14 [1,4,0,10,11,7,12,13,3,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step151360 : Forces 14 118 14 [1,4,0,10,11,7,12,0,3,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step115227 : Forces 14 118 13 [1,4,0,10,11,7,12,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151359⟩, True.intro⟩, step151360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115228 : Forces 14 118 13 [1,4,0,10,11,7,0,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115229 : Forces 14 118 13 [1,4,0,10,11,7,0,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68863 : Forces 14 118 12 [1,4,0,10,11,7,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115227⟩, step115228⟩, True.intro⟩, step115229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115230 : Forces 14 118 13 [1,4,0,10,0,7,11,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115231 : Forces 14 118 13 [1,4,12,10,0,7,11,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151361 : Forces 14 118 14 [1,4,0,10,12,7,11,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151362 : Forces 14 118 14 [1,4,13,10,12,7,11,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step168843 : Forces 14 118 15 [1,4,0,10,12,7,11,13,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step168844 : Forces 14 118 15 [1,4,14,10,12,7,11,13,3,0,9,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step168845 : Forces 14 118 15 [1,4,0,10,12,7,11,13,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151363 : Forces 14 118 14 [1,4,0,10,12,7,11,13,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151364 : Forces 14 118 14 [1,4,0,10,12,7,11,0,3,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step115232 : Forces 14 118 13 [1,4,0,10,12,7,11,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151363⟩, True.intro⟩, step151364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115233 : Forces 14 118 13 [1,4,0,10,0,7,11,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115234 : Forces 14 118 13 [1,4,0,10,0,7,11,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68864 : Forces 14 118 12 [1,4,0,10,0,7,11,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115231⟩, True.intro⟩, step115232⟩, True.intro⟩, True.intro⟩, step115233⟩, True.intro⟩, step115234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115235 : Forces 14 118 13 [1,4,0,10,0,7,0,11,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115236 : Forces 14 118 13 [1,4,12,10,0,7,0,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151365 : Forces 14 118 14 [1,4,0,10,12,7,0,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step151366 : Forces 14 118 14 [1,4,13,10,12,7,0,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step183513 : Forces 14 118 17 [1,4,0,10,12,7,13,11,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183514 : Forces 14 118 17 [1,4,16,10,12,7,13,11,3,0,9,6,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step183515 : Forces 14 118 17 [1,4,0,10,12,7,13,11,3,16,9,6,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step177925 : Forces 14 118 16 [1,4,0,10,12,7,13,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168846 : Forces 14 118 15 [1,4,0,10,12,7,13,11,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177925
  decide +kernel

theorem step151367 : Forces 14 118 14 [1,4,0,10,12,7,13,11,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step168846
  decide +kernel

theorem step151368 : Forces 14 118 14 [1,4,0,10,12,7,0,11,3,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step115237 : Forces 14 118 13 [1,4,0,10,12,7,0,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151367⟩, True.intro⟩, True.intro⟩, step151368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151369 : Forces 14 118 14 [1,4,0,10,0,7,12,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151370 : Forces 14 118 14 [1,4,13,10,0,7,12,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151371 : Forces 14 118 14 [1,4,0,10,13,7,12,11,3,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step151372 : Forces 14 118 14 [1,4,0,10,0,7,12,11,3,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step115238 : Forces 14 118 13 [1,4,0,10,0,7,12,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151370⟩, True.intro⟩, step151371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115239 : Forces 14 118 13 [1,4,0,10,0,7,0,11,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68865 : Forces 14 118 12 [1,4,0,10,0,7,0,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115236⟩, True.intro⟩, step115237⟩, True.intro⟩, step115238⟩, True.intro⟩, True.intro⟩, step115239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68866 : Forces 14 118 12 [1,4,0,10,0,7,0,0,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36330 : Forces 14 118 11 [1,4,0,10,0,7,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68862⟩, True.intro⟩, step68863⟩, True.intro⟩, step68864⟩, step68865⟩, True.intro⟩, step68866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36331 : Forces 14 118 11 [1,4,0,0,10,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step36332 : Forces 14 118 11 [1,4,0,0,0,7,10,0,3,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step68867 : Forces 14 118 12 [1,4,0,0,0,7,0,10,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68868 : Forces 14 118 12 [1,4,11,0,0,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115240 : Forces 14 118 13 [1,4,0,11,0,7,0,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115241 : Forces 14 118 13 [1,4,12,11,0,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168847 : Forces 14 118 15 [1,4,0,11,12,7,0,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168848 : Forces 14 118 15 [1,4,14,11,12,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step183516 : Forces 14 118 17 [1,4,0,11,12,7,14,10,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183517 : Forces 14 118 17 [1,4,16,11,12,7,14,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step183518 : Forces 14 118 17 [1,4,0,11,12,7,14,10,3,16,9,6,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step177926 : Forces 14 118 16 [1,4,0,11,12,7,14,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168849 : Forces 14 118 15 [1,4,0,11,12,7,14,10,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177926
  decide +kernel

theorem step168850 : Forces 14 118 15 [1,4,0,11,12,7,0,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151373 : Forces 14 118 14 [1,4,0,11,12,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168849⟩, True.intro⟩, True.intro⟩, step168850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115242 : Forces 14 118 13 [1,4,0,11,12,7,0,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151373
  decide +kernel

theorem step168851 : Forces 14 118 15 [1,4,0,11,0,7,12,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168852 : Forces 14 118 15 [1,4,14,11,0,7,12,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step168853 : Forces 14 118 15 [1,4,0,11,14,7,12,10,3,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step168854 : Forces 14 118 15 [1,4,0,11,0,7,12,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151374 : Forces 14 118 14 [1,4,0,11,0,7,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168852⟩, True.intro⟩, step168853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115243 : Forces 14 118 13 [1,4,0,11,0,7,12,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151374
  decide +kernel

theorem step115244 : Forces 14 118 13 [1,4,0,11,0,7,0,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68869 : Forces 14 118 12 [1,4,0,11,0,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115241⟩, True.intro⟩, step115242⟩, True.intro⟩, step115243⟩, True.intro⟩, True.intro⟩, step115244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115245 : Forces 14 118 13 [1,4,0,0,11,7,0,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step115246 : Forces 14 118 13 [1,4,12,0,11,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168855 : Forces 14 118 15 [1,4,0,12,11,7,0,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168856 : Forces 14 118 15 [1,4,14,12,11,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step183519 : Forces 14 118 17 [1,4,0,12,11,7,14,10,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183520 : Forces 14 118 17 [1,4,16,12,11,7,14,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step183521 : Forces 14 118 17 [1,4,0,12,11,7,14,10,3,16,9,6,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step177927 : Forces 14 118 16 [1,4,0,12,11,7,14,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168857 : Forces 14 118 15 [1,4,0,12,11,7,14,10,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177927
  decide +kernel

theorem step168858 : Forces 14 118 15 [1,4,0,12,11,7,0,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151375 : Forces 14 118 14 [1,4,0,12,11,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168857⟩, True.intro⟩, True.intro⟩, step168858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115247 : Forces 14 118 13 [1,4,0,12,11,7,0,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151375
  decide +kernel

theorem step168859 : Forces 14 118 15 [1,4,0,0,11,7,12,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step168860 : Forces 14 118 15 [1,4,14,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step168861 : Forces 14 118 15 [1,4,0,14,11,7,12,10,3,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step168862 : Forces 14 118 15 [1,4,0,0,11,7,12,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151376 : Forces 14 118 14 [1,4,0,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168860⟩, step168861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115248 : Forces 14 118 13 [1,4,0,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151376
  decide +kernel

theorem step115249 : Forces 14 118 13 [1,4,0,0,11,7,0,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68870 : Forces 14 118 12 [1,4,0,0,11,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115246⟩, step115247⟩, True.intro⟩, True.intro⟩, step115248⟩, True.intro⟩, True.intro⟩, step115249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115250 : Forces 14 118 13 [1,4,0,0,0,7,11,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step115251 : Forces 14 118 13 [1,4,12,0,0,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168863 : Forces 14 118 15 [1,4,0,12,0,7,11,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168864 : Forces 14 118 15 [1,4,14,12,0,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step168865 : Forces 14 118 15 [1,4,0,12,14,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step168866 : Forces 14 118 15 [1,4,0,12,0,7,11,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151377 : Forces 14 118 14 [1,4,0,12,0,7,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168864⟩, True.intro⟩, step168865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115252 : Forces 14 118 13 [1,4,0,12,0,7,11,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151377
  decide +kernel

theorem step115253 : Forces 14 118 13 [1,4,0,0,12,7,11,10,3,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x6cd5246a902d4714a31334618830c2),(1429,p 0xa94a4891c318818c2),(1428,p 0x2108)] ?_
  decide +kernel

theorem step115254 : Forces 14 118 13 [1,4,0,0,0,7,11,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68871 : Forces 14 118 12 [1,4,0,0,0,7,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115251⟩, step115252⟩, step115253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68872 : Forces 14 118 12 [1,4,0,0,0,7,0,10,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step36333 : Forces 14 118 11 [1,4,0,0,0,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68868⟩, step68869⟩, step68870⟩, True.intro⟩, step68871⟩, True.intro⟩, True.intro⟩, step68872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36334 : Forces 14 118 11 [1,4,0,0,0,7,0,0,3,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step19246 : Forces 14 118 10 [1,4,0,0,0,7,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step36328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36329⟩, step36330⟩, step36331⟩, True.intro⟩, step36332⟩, step36333⟩, True.intro⟩, step36334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19247 : Forces 14 118 10 [1,4,0,0,0,0,7,0,3,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36335 : Forces 14 118 11 [1,4,9,0,0,0,7,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step36336 : Forces 14 118 11 [1,4,9,10,0,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x6db35492a520e4cf1ca40c51862883142),(454,p 0x6db35492a4a0e44f18a40a51852882942),(1515,p 0xdaa52924c941c79a2948),(1061,p 0x318c)] ?_
  decide +kernel

theorem step68873 : Forces 14 118 12 [1,4,9,0,10,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step68874 : Forces 14 118 12 [1,4,9,11,10,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step115255 : Forces 14 118 13 [1,4,9,0,10,11,7,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115256 : Forces 14 118 13 [1,4,9,12,10,11,7,0,3,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step115257 : Forces 14 118 13 [1,4,9,0,10,11,7,12,3,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x1954a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step183522 : Forces 14 118 17 [1,4,9,0,10,11,7,0,3,12,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183523 : Forces 14 118 17 [1,4,9,16,10,11,7,0,3,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step183524 : Forces 14 118 17 [1,4,9,0,10,11,7,16,3,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step183525 : Forces 14 118 17 [1,4,9,0,10,11,7,0,3,12,16,6,2] [] Required := by
  refine collision 4 7 9 11 28 ?_
  decide +kernel

theorem step177928 : Forces 14 118 16 [1,4,9,0,10,11,7,0,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step183522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183524⟩, True.intro⟩, True.intro⟩, step183525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168867 : Forces 14 118 15 [1,4,9,0,10,11,7,0,3,12,0,6,2] [] Required := by
  refine advance 8 10 ?_ step177928
  decide +kernel

theorem step151378 : Forces 14 118 14 [1,4,9,0,10,11,7,0,3,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168867
  decide +kernel

theorem step115258 : Forces 14 118 13 [1,4,9,0,10,11,7,0,3,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step151378
  decide +kernel

theorem step115259 : Forces 14 118 13 [1,4,9,0,10,11,7,0,3,0,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step68875 : Forces 14 118 12 [1,4,9,0,10,11,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115257⟩, True.intro⟩, step115258⟩, step115259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68876 : Forces 14 118 12 [1,4,9,0,10,0,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step68877 : Forces 14 118 12 [1,4,9,0,10,0,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step115260 : Forces 14 118 13 [1,4,9,0,10,0,7,0,3,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115261 : Forces 14 118 13 [1,4,9,12,10,0,7,0,3,0,11,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c83143988),(455,p 0xa94a49325071e398a)] ?_
  decide +kernel

theorem step115262 : Forces 14 118 13 [1,4,9,0,10,12,7,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step115263 : Forces 14 118 13 [1,4,9,0,10,0,7,12,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step115264 : Forces 14 118 13 [1,4,9,0,10,0,7,0,3,12,11,6,2] [] Required := by
  refine priced 10001 [(517,p 0x2e520e4c831478c41852082902),(62,p 0x2a4a0e44831478a41852082902),(27,p 0x2a4a0e44731468a41852082902),(418,p 0x2a4a0e44731468841842082102),(27,p 0x264a0e3c731468841842082102),(10,p 0x26420e3c63143108),(99,p 0x26420e3c63142908),(275,p 0x26420e3c63142108),(89,p 0x26420e3463142108),(10,p 0x89083863182108),(179,p 0x1084063182108)] ?_
  decide +kernel

theorem step68878 : Forces 14 118 12 [1,4,9,0,10,0,7,0,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step115260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115261⟩, True.intro⟩, step115262⟩, True.intro⟩, step115263⟩, True.intro⟩, step115264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36337 : Forces 14 118 11 [1,4,9,0,10,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68874⟩, True.intro⟩, step68875⟩, True.intro⟩, step68876⟩, True.intro⟩, step68877⟩, step68878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68879 : Forces 14 118 12 [1,4,9,0,0,10,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step68880 : Forces 14 118 12 [1,4,9,11,0,10,7,0,3,0,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step115265 : Forces 14 118 13 [1,4,9,0,11,10,7,0,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115266 : Forces 14 118 13 [1,4,9,12,11,10,7,0,3,0,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step115267 : Forces 14 118 13 [1,4,9,0,11,10,7,12,3,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x1954a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step115268 : Forces 14 118 13 [1,4,9,0,11,10,7,0,3,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step177929 : Forces 14 118 16 [1,4,9,0,11,10,7,0,3,0,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step177930 : Forces 14 118 16 [1,4,9,15,11,10,7,0,3,0,12,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step177931 : Forces 14 118 16 [1,4,9,0,11,10,7,15,3,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step177932 : Forces 14 118 16 [1,4,9,0,11,10,7,0,3,15,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step168868 : Forces 14 118 15 [1,4,9,0,11,10,7,0,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step177929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177931⟩, True.intro⟩, step177932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151379 : Forces 14 118 14 [1,4,9,0,11,10,7,0,3,0,12,6,2] [] Required := by
  refine advance 0 3 ?_ step168868
  decide +kernel

theorem step115269 : Forces 14 118 13 [1,4,9,0,11,10,7,0,3,0,12,6,2] [] Required := by
  refine advance 1 3 ?_ step151379
  decide +kernel

theorem step68881 : Forces 14 118 12 [1,4,9,0,11,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115267⟩, True.intro⟩, step115268⟩, step115269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68882 : Forces 14 118 12 [1,4,9,0,0,10,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step68883 : Forces 14 118 12 [1,4,9,0,0,10,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step68884 : Forces 14 118 12 [1,4,9,0,0,10,7,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36338 : Forces 14 118 11 [1,4,9,0,0,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68880⟩, step68881⟩, True.intro⟩, True.intro⟩, step68882⟩, True.intro⟩, step68883⟩, step68884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36339 : Forces 14 118 11 [1,4,9,0,0,0,7,10,3,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step36340 : Forces 14 118 11 [1,4,9,0,0,0,7,0,3,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step36341 : Forces 14 118 11 [1,4,9,0,0,0,7,0,3,0,10,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x2e5a924c941c79e58841842082102),(1666,p 0xa94a4894207962108)] ?_
  decide +kernel

theorem step19248 : Forces 14 118 10 [1,4,9,0,0,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36336⟩, step36337⟩, step36338⟩, True.intro⟩, step36339⟩, True.intro⟩, step36340⟩, step36341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36342 : Forces 14 118 11 [1,4,0,9,0,0,7,0,3,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36343 : Forces 14 118 11 [1,4,10,9,0,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 10002 [(152,p 0x6db35492a520e4cf1ca40c51862883142),(454,p 0x6db35492a4a0e44f18a40a51852882942),(1515,p 0xdaa52924c941c79a2948),(1061,p 0x318c)] ?_
  decide +kernel

theorem step68885 : Forces 14 118 12 [1,4,0,9,10,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68886 : Forces 14 118 12 [1,4,11,9,10,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(377,p 0x1b6cd524b94839324c50e620630c3184),(189,p 0x6db35492e520e4c83143988),(189,p 0x6db35492a4a0e4c73143188),(188,p 0x6db31492a4a0e4c73143188),(189,p 0x36a94a49325071e318a),(189,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step68887 : Forces 14 118 12 [1,4,0,9,10,11,7,0,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step68888 : Forces 14 118 12 [1,4,0,9,10,0,7,11,3,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x36d9aa48b520528e4c9314398834518828c2),(222,p 0x36d9aa48a520528e4c831439882c518828c2),(222,p 0x6d529491e318a24418820c2)] ?_
  decide +kernel

theorem step68889 : Forces 14 118 12 [1,4,0,9,10,0,7,0,3,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step68890 : Forces 14 118 12 [1,4,0,9,10,0,7,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step36344 : Forces 14 118 11 [1,4,0,9,10,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68886⟩, True.intro⟩, True.intro⟩, step68887⟩, True.intro⟩, step68888⟩, True.intro⟩, step68889⟩, step68890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68891 : Forces 14 118 12 [1,4,0,9,0,10,7,0,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step68892 : Forces 14 118 12 [1,4,11,9,0,10,7,0,3,0,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step68893 : Forces 14 118 12 [1,4,0,9,11,10,7,0,3,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step115270 : Forces 14 118 13 [1,4,0,9,0,10,7,11,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115271 : Forces 14 118 13 [1,4,12,9,0,10,7,11,3,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step115272 : Forces 14 118 13 [1,4,0,9,12,10,7,11,3,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step115273 : Forces 14 118 13 [1,4,0,9,0,10,7,11,3,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step115274 : Forces 14 118 13 [1,4,0,9,0,10,7,11,3,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step68894 : Forces 14 118 12 [1,4,0,9,0,10,7,11,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115271⟩, True.intro⟩, step115272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115273⟩, step115274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68895 : Forces 14 118 12 [1,4,0,9,0,10,7,0,3,11,0,6,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step68896 : Forces 14 118 12 [1,4,0,9,0,10,7,0,3,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step36345 : Forces 14 118 11 [1,4,0,9,0,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68892⟩, True.intro⟩, step68893⟩, True.intro⟩, True.intro⟩, step68894⟩, True.intro⟩, step68895⟩, step68896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68897 : Forces 14 118 12 [1,4,0,9,0,0,7,10,3,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step68898 : Forces 14 118 12 [1,4,11,9,0,0,7,10,3,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step68899 : Forces 14 118 12 [1,4,0,9,11,0,7,10,3,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step115275 : Forces 14 118 13 [1,4,0,9,0,11,7,10,3,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step115276 : Forces 14 118 13 [1,4,12,9,0,11,7,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step115277 : Forces 14 118 13 [1,4,0,9,12,11,7,10,3,0,0,6,2] [] Required := by
  refine priced 9998 [(771,p 0x36d9aa48b520528e34518828c2),(143,p 0x1b64c524529024418820c2),(57,p 0xdaa529224418820c2),(39,p 0xdaa52921c318818c2),(323,p 0x3652941c318818c2),(10,p 0x6ad6)] ?_
  decide +kernel

theorem step115278 : Forces 14 118 13 [1,4,0,9,0,11,7,10,3,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step115279 : Forces 14 118 13 [1,4,0,9,0,11,7,10,3,0,12,6,2] [] Required := by
  refine collision 6 9 10 13 20 ?_
  decide +kernel

theorem step68900 : Forces 14 118 12 [1,4,0,9,0,11,7,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step115275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115276⟩, True.intro⟩, step115277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115278⟩, step115279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68901 : Forces 14 118 12 [1,4,0,9,0,0,7,10,3,11,0,6,2] [] Required := by
  refine priced 10000 [(159,p 0x1b356a1ab48d5a0aa2394834518828c2),(555,p 0x1b356a1ab48b5a09a2394834518828c2),(159,p 0x1b356a1ab48b5a09a231482c518828c2),(238,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step68902 : Forces 14 118 12 [1,4,0,9,0,0,7,10,3,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step36346 : Forces 14 118 11 [1,4,0,9,0,0,7,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step68897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68898⟩, True.intro⟩, step68899⟩, step68900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68901⟩, step68902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36347 : Forces 14 118 11 [1,4,0,9,0,0,7,0,3,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41caa2394834518828c2),(527,p 0x6cd5a86ad254a41c99e31482c518828c2)] ?_
  decide +kernel

theorem step68903 : Forces 14 118 12 [1,4,0,9,0,0,7,0,3,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68904 : Forces 14 118 12 [1,4,11,9,0,0,7,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step115280 : Forces 14 118 13 [1,4,0,9,11,0,7,0,3,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115281 : Forces 14 118 13 [1,4,12,9,11,0,7,0,3,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step151380 : Forces 14 118 14 [1,4,0,9,11,12,7,0,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151381 : Forces 14 118 14 [1,4,13,9,11,12,7,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151382 : Forces 14 118 14 [1,4,0,9,11,12,7,13,3,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step151383 : Forces 14 118 14 [1,4,0,9,11,12,7,0,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115282 : Forces 14 118 13 [1,4,0,9,11,12,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151382⟩, True.intro⟩, step151383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151384 : Forces 14 118 14 [1,4,0,9,11,0,7,12,3,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step151385 : Forces 14 118 14 [1,4,13,9,11,0,7,12,3,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step151386 : Forces 14 118 14 [1,4,0,9,11,13,7,12,3,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step151387 : Forces 14 118 14 [1,4,0,9,11,0,7,12,3,13,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step115283 : Forces 14 118 13 [1,4,0,9,11,0,7,12,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step151384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151385⟩, True.intro⟩, True.intro⟩, step151386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115284 : Forces 14 118 13 [1,4,0,9,11,0,7,0,3,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68905 : Forces 14 118 12 [1,4,0,9,11,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step115280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115281⟩, True.intro⟩, True.intro⟩, step115282⟩, True.intro⟩, step115283⟩, True.intro⟩, step115284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68906 : Forces 14 118 12 [1,4,0,9,0,11,7,0,3,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step68907 : Forces 14 118 12 [1,4,0,9,0,0,7,11,3,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step68908 : Forces 14 118 12 [1,4,0,9,0,0,7,0,3,11,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36348 : Forces 14 118 11 [1,4,0,9,0,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step68903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68904⟩, True.intro⟩, step68905⟩, step68906⟩, True.intro⟩, step68907⟩, True.intro⟩, step68908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19249 : Forces 14 118 10 [1,4,0,9,0,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step36342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36343⟩, True.intro⟩, step36344⟩, step36345⟩, True.intro⟩, step36346⟩, True.intro⟩, step36347⟩, step36348⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
