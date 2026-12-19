import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31651 : Forces 14 118 11 [1,3,0,6,0,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step31652 : Forces 14 118 11 [1,3,10,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step31653 : Forces 14 118 11 [1,3,0,6,10,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step58308 : Forces 14 118 12 [1,3,0,6,0,10,0,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step58309 : Forces 14 118 12 [1,3,11,6,0,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99921 : Forces 14 118 13 [1,3,0,6,11,10,0,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step99922 : Forces 14 118 13 [1,3,12,6,11,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140736 : Forces 14 118 14 [1,3,0,6,11,10,12,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140737 : Forces 14 118 14 [1,3,13,6,11,10,12,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140738 : Forces 14 118 14 [1,3,0,6,11,10,12,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140739 : Forces 14 118 14 [1,3,0,6,11,10,12,0,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step99923 : Forces 14 118 13 [1,3,0,6,11,10,12,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140738⟩, True.intro⟩, step140739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140740 : Forces 14 118 14 [1,3,0,6,11,10,0,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140741 : Forces 14 118 14 [1,3,13,6,11,10,0,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175865 : Forces 14 118 16 [1,3,0,6,11,10,13,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175866 : Forces 14 118 16 [1,3,15,6,11,10,13,12,8,0,9,5,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step175867 : Forces 14 118 16 [1,3,0,6,11,10,13,12,8,15,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step165265 : Forces 14 118 15 [1,3,0,6,11,10,13,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step175865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140742 : Forces 14 118 14 [1,3,0,6,11,10,13,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165265
  decide +kernel

theorem step140743 : Forces 14 118 14 [1,3,0,6,11,10,0,12,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step99924 : Forces 14 118 13 [1,3,0,6,11,10,0,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140742⟩, True.intro⟩, True.intro⟩, step140743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99925 : Forces 14 118 13 [1,3,0,6,11,10,0,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step58310 : Forces 14 118 12 [1,3,0,6,11,10,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99923⟩, step99924⟩, True.intro⟩, step99925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99926 : Forces 14 118 13 [1,3,0,6,0,10,11,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99927 : Forces 14 118 13 [1,3,12,6,0,10,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140744 : Forces 14 118 14 [1,3,0,6,12,10,11,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140745 : Forces 14 118 14 [1,3,13,6,12,10,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140746 : Forces 14 118 14 [1,3,0,6,12,10,11,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140747 : Forces 14 118 14 [1,3,0,6,12,10,11,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step99928 : Forces 14 118 13 [1,3,0,6,12,10,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140746⟩, True.intro⟩, step140747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140748 : Forces 14 118 14 [1,3,0,6,0,10,11,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140749 : Forces 14 118 14 [1,3,13,6,0,10,11,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140750 : Forces 14 118 14 [1,3,0,6,13,10,11,12,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step140751 : Forces 14 118 14 [1,3,0,6,0,10,11,12,8,13,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step99929 : Forces 14 118 13 [1,3,0,6,0,10,11,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140749⟩, True.intro⟩, step140750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99930 : Forces 14 118 13 [1,3,0,6,0,10,11,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58311 : Forces 14 118 12 [1,3,0,6,0,10,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99927⟩, True.intro⟩, step99928⟩, True.intro⟩, True.intro⟩, step99929⟩, True.intro⟩, step99930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99931 : Forces 14 118 13 [1,3,0,6,0,10,0,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99932 : Forces 14 118 13 [1,3,12,6,0,10,0,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140752 : Forces 14 118 14 [1,3,0,6,12,10,0,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140753 : Forces 14 118 14 [1,3,13,6,12,10,0,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175868 : Forces 14 118 16 [1,3,0,6,12,10,13,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175869 : Forces 14 118 16 [1,3,15,6,12,10,13,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175870 : Forces 14 118 16 [1,3,0,6,12,10,13,11,8,15,9,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step165266 : Forces 14 118 15 [1,3,0,6,12,10,13,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step175868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140754 : Forces 14 118 14 [1,3,0,6,12,10,13,11,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165266
  decide +kernel

theorem step140755 : Forces 14 118 14 [1,3,0,6,12,10,0,11,8,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step99933 : Forces 14 118 13 [1,3,0,6,12,10,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140754⟩, True.intro⟩, True.intro⟩, step140755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140756 : Forces 14 118 14 [1,3,0,6,0,10,12,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140757 : Forces 14 118 14 [1,3,13,6,0,10,12,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140758 : Forces 14 118 14 [1,3,0,6,13,10,12,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140759 : Forces 14 118 14 [1,3,0,6,0,10,12,11,8,13,9,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step99934 : Forces 14 118 13 [1,3,0,6,0,10,12,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140757⟩, True.intro⟩, step140758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99935 : Forces 14 118 13 [1,3,0,6,0,10,0,11,8,12,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58312 : Forces 14 118 12 [1,3,0,6,0,10,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99932⟩, True.intro⟩, step99933⟩, True.intro⟩, step99934⟩, True.intro⟩, True.intro⟩, step99935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58313 : Forces 14 118 12 [1,3,0,6,0,10,0,0,8,11,9,5,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step31654 : Forces 14 118 11 [1,3,0,6,0,10,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step58308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58309⟩, True.intro⟩, step58310⟩, True.intro⟩, step58311⟩, step58312⟩, True.intro⟩, step58313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58314 : Forces 14 118 12 [1,3,0,6,0,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58315 : Forces 14 118 12 [1,3,11,6,0,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99936 : Forces 14 118 13 [1,3,0,6,11,0,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step99937 : Forces 14 118 13 [1,3,12,6,11,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140760 : Forces 14 118 14 [1,3,0,6,11,12,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140761 : Forces 14 118 14 [1,3,13,6,11,12,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140762 : Forces 14 118 14 [1,3,0,6,11,12,10,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step140763 : Forces 14 118 14 [1,3,0,6,11,12,10,0,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99938 : Forces 14 118 13 [1,3,0,6,11,12,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140762⟩, True.intro⟩, step140763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140764 : Forces 14 118 14 [1,3,0,6,11,0,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140765 : Forces 14 118 14 [1,3,13,6,11,0,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140766 : Forces 14 118 14 [1,3,0,6,11,13,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140767 : Forces 14 118 14 [1,3,0,6,11,0,10,12,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99939 : Forces 14 118 13 [1,3,0,6,11,0,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140765⟩, True.intro⟩, True.intro⟩, step140766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99940 : Forces 14 118 13 [1,3,0,6,11,0,10,0,8,12,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step58316 : Forces 14 118 12 [1,3,0,6,11,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99937⟩, True.intro⟩, True.intro⟩, step99938⟩, True.intro⟩, step99939⟩, True.intro⟩, step99940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99941 : Forces 14 118 13 [1,3,0,6,0,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99942 : Forces 14 118 13 [1,3,12,6,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140768 : Forces 14 118 14 [1,3,0,6,12,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140769 : Forces 14 118 14 [1,3,13,6,12,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140770 : Forces 14 118 14 [1,3,0,6,12,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step140771 : Forces 14 118 14 [1,3,0,6,12,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99943 : Forces 14 118 13 [1,3,0,6,12,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140770⟩, True.intro⟩, step140771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140772 : Forces 14 118 14 [1,3,0,6,0,11,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140773 : Forces 14 118 14 [1,3,13,6,0,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140774 : Forces 14 118 14 [1,3,0,6,13,11,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140775 : Forces 14 118 14 [1,3,0,6,0,11,10,12,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99944 : Forces 14 118 13 [1,3,0,6,0,11,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140773⟩, True.intro⟩, step140774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99945 : Forces 14 118 13 [1,3,0,6,0,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step58317 : Forces 14 118 12 [1,3,0,6,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99942⟩, True.intro⟩, step99943⟩, True.intro⟩, True.intro⟩, step99944⟩, True.intro⟩, step99945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99946 : Forces 14 118 13 [1,3,0,6,0,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99947 : Forces 14 118 13 [1,3,12,6,0,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140776 : Forces 14 118 14 [1,3,0,6,12,0,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140777 : Forces 14 118 14 [1,3,13,6,12,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175871 : Forces 14 118 16 [1,3,0,6,12,13,10,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175872 : Forces 14 118 16 [1,3,15,6,12,13,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175873 : Forces 14 118 16 [1,3,0,6,12,13,10,11,8,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step165267 : Forces 14 118 15 [1,3,0,6,12,13,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step175871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140778 : Forces 14 118 14 [1,3,0,6,12,13,10,11,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165267
  decide +kernel

theorem step140779 : Forces 14 118 14 [1,3,0,6,12,0,10,11,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99948 : Forces 14 118 13 [1,3,0,6,12,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140777⟩, True.intro⟩, True.intro⟩, step140778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140780 : Forces 14 118 14 [1,3,0,6,0,12,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140781 : Forces 14 118 14 [1,3,13,6,0,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140782 : Forces 14 118 14 [1,3,0,6,13,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140783 : Forces 14 118 14 [1,3,0,6,0,12,10,11,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99949 : Forces 14 118 13 [1,3,0,6,0,12,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140781⟩, True.intro⟩, step140782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99950 : Forces 14 118 13 [1,3,0,6,0,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step58318 : Forces 14 118 12 [1,3,0,6,0,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99947⟩, True.intro⟩, step99948⟩, step99949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58319 : Forces 14 118 12 [1,3,0,6,0,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 10000 [(175,p 0x5ca41c9a2414834518828c2),(351,p 0x5ca41c9a2394834518828c2),(176,p 0x54941c99e39482c518828c2),(351,p 0x54941c89e314824418820c2),(175,p 0x4c941c89a314824418820c2),(176,p 0x8420318c),(175,p 0x4210)] ?_
  decide +kernel

theorem step31655 : Forces 14 118 11 [1,3,0,6,0,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step58314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58315⟩, True.intro⟩, step58316⟩, step58317⟩, True.intro⟩, step58318⟩, True.intro⟩, step58319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58320 : Forces 14 118 12 [1,3,0,6,0,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step58321 : Forces 14 118 12 [1,3,11,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step99951 : Forces 14 118 13 [1,3,0,6,11,0,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step99952 : Forces 14 118 13 [1,3,12,6,11,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step140784 : Forces 14 118 14 [1,3,0,6,11,12,0,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step140785 : Forces 14 118 14 [1,3,13,6,11,12,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140786 : Forces 14 118 14 [1,3,0,6,11,12,13,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step140787 : Forces 14 118 14 [1,3,0,6,11,12,0,10,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step99953 : Forces 14 118 13 [1,3,0,6,11,12,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140786⟩, True.intro⟩, True.intro⟩, step140787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140788 : Forces 14 118 14 [1,3,0,6,11,0,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140789 : Forces 14 118 14 [1,3,13,6,11,0,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140790 : Forces 14 118 14 [1,3,0,6,11,13,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140791 : Forces 14 118 14 [1,3,0,6,11,0,12,10,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99954 : Forces 14 118 13 [1,3,0,6,11,0,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140789⟩, True.intro⟩, True.intro⟩, step140790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99955 : Forces 14 118 13 [1,3,0,6,11,0,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step58322 : Forces 14 118 12 [1,3,0,6,11,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99952⟩, True.intro⟩, True.intro⟩, step99953⟩, step99954⟩, True.intro⟩, True.intro⟩, step99955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99956 : Forces 14 118 13 [1,3,0,6,0,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99957 : Forces 14 118 13 [1,3,12,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99958 : Forces 14 118 13 [1,3,0,6,12,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140792 : Forces 14 118 14 [1,3,0,6,0,11,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140793 : Forces 14 118 14 [1,3,13,6,0,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step140794 : Forces 14 118 14 [1,3,0,6,13,11,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140795 : Forces 14 118 14 [1,3,0,6,0,11,12,10,8,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step99959 : Forces 14 118 13 [1,3,0,6,0,11,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140793⟩, True.intro⟩, step140794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99960 : Forces 14 118 13 [1,3,0,6,0,11,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step58323 : Forces 14 118 12 [1,3,0,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99957⟩, True.intro⟩, step99958⟩, True.intro⟩, step99959⟩, True.intro⟩, True.intro⟩, step99960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99961 : Forces 14 118 13 [1,3,0,6,0,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99962 : Forces 14 118 13 [1,3,12,6,0,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step99963 : Forces 14 118 13 [1,3,0,6,12,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140796 : Forces 14 118 14 [1,3,0,6,0,12,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140797 : Forces 14 118 14 [1,3,13,6,0,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step175874 : Forces 14 118 16 [1,3,0,6,13,12,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step175875 : Forces 14 118 16 [1,3,15,6,13,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step175876 : Forces 14 118 16 [1,3,0,6,13,12,11,10,8,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step165268 : Forces 14 118 15 [1,3,0,6,13,12,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step175874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140798 : Forces 14 118 14 [1,3,0,6,13,12,11,10,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165268
  decide +kernel

theorem step140799 : Forces 14 118 14 [1,3,0,6,0,12,11,10,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step99964 : Forces 14 118 13 [1,3,0,6,0,12,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step140796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140797⟩, True.intro⟩, step140798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99965 : Forces 14 118 13 [1,3,0,6,0,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step58324 : Forces 14 118 12 [1,3,0,6,0,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step99961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99962⟩, True.intro⟩, step99963⟩, step99964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58325 : Forces 14 118 12 [1,3,0,6,0,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step31656 : Forces 14 118 11 [1,3,0,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step58320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58321⟩, True.intro⟩, step58322⟩, step58323⟩, step58324⟩, True.intro⟩, True.intro⟩, step58325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31657 : Forces 14 118 11 [1,3,0,6,0,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 10001 [(417,p 0xcaa9a2414834518828c2),(416,p 0xaa699e39482c418820c2),(417,p 0x9a689a31482c418820c2)] ?_
  decide +kernel

theorem step17295 : Forces 14 118 10 [1,3,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step31651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31652⟩, True.intro⟩, step31653⟩, step31654⟩, step31655⟩, step31656⟩, True.intro⟩, step31657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17296 : Forces 14 118 10 [1,3,0,6,0,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step17297 : Forces 14 118 10 [1,3,9,6,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab51755544d18a40a51852882942)] ?_
  decide +kernel

theorem step31658 : Forces 14 118 11 [1,3,0,6,9,0,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398834518828c2),(2,p 0xd9ab515553447314318824418820c2),(2,p 0xd5ac9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31659 : Forces 14 118 11 [1,3,10,6,9,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step31660 : Forces 14 118 11 [1,3,0,6,9,10,0,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8daea92730839441c834518828c2),(527,p 0x6cd5a8daa990730839439c82c518828c2)] ?_
  decide +kernel

theorem step31661 : Forces 14 118 11 [1,3,0,6,9,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x6cd5a8daa520e4c831441882c518828c2),(445,p 0x6cd5a8daa520e44831439882c518828c2),(222,p 0x6cd5a8caa4a0e44831439882c518828c2),(222,p 0x16b588420318c)] ?_
  decide +kernel

theorem step58326 : Forces 14 118 12 [1,3,0,6,9,0,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58327 : Forces 14 118 12 [1,3,11,6,9,0,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step99966 : Forces 14 118 13 [1,3,0,6,9,11,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99967 : Forces 14 118 13 [1,3,12,6,9,11,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step140800 : Forces 14 118 14 [1,3,0,6,9,11,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140801 : Forces 14 118 14 [1,3,13,6,9,11,12,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step140802 : Forces 14 118 14 [1,3,0,6,9,11,12,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step140803 : Forces 14 118 14 [1,3,0,6,9,11,12,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99968 : Forces 14 118 13 [1,3,0,6,9,11,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140802⟩, True.intro⟩, step140803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99969 : Forces 14 118 13 [1,3,0,6,9,11,0,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99970 : Forces 14 118 13 [1,3,0,6,9,11,0,10,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step58328 : Forces 14 118 12 [1,3,0,6,9,11,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99968⟩, True.intro⟩, step99969⟩, True.intro⟩, step99970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58329 : Forces 14 118 12 [1,3,0,6,9,0,11,10,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step58330 : Forces 14 118 12 [1,3,0,6,9,0,0,10,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58331 : Forces 14 118 12 [1,3,0,6,9,0,0,10,0,8,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831439882c518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step31662 : Forces 14 118 11 [1,3,0,6,9,0,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58327⟩, True.intro⟩, True.intro⟩, step58328⟩, step58329⟩, True.intro⟩, step58330⟩, True.intro⟩, step58331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31663 : Forces 14 118 11 [1,3,0,6,9,0,0,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step31664 : Forces 14 118 11 [1,3,0,6,9,0,0,0,0,8,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17298 : Forces 14 118 10 [1,3,0,6,9,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31659⟩, True.intro⟩, True.intro⟩, step31660⟩, step31661⟩, step31662⟩, step31663⟩, True.intro⟩, step31664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31665 : Forces 14 118 11 [1,3,0,6,0,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step31666 : Forces 14 118 11 [1,3,10,6,0,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1b2d6a2a9a239cc3462902946),(1429,p 0xd96b5154d11ce61a2948),(714,p 0x18b5954d11ce61a2948),(1429,p 0x94a439ce)] ?_
  decide +kernel

theorem step58332 : Forces 14 118 12 [1,3,0,6,10,9,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step58333 : Forces 14 118 12 [1,3,11,6,10,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step99971 : Forces 14 118 13 [1,3,0,6,10,9,11,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99972 : Forces 14 118 13 [1,3,12,6,10,9,11,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140804 : Forces 14 118 14 [1,3,0,6,10,9,11,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140805 : Forces 14 118 14 [1,3,13,6,10,9,11,12,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step140806 : Forces 14 118 14 [1,3,0,6,10,9,11,12,13,8,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step140807 : Forces 14 118 14 [1,3,0,6,10,9,11,12,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step99973 : Forces 14 118 13 [1,3,0,6,10,9,11,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140806⟩, True.intro⟩, step140807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99974 : Forces 14 118 13 [1,3,0,6,10,9,11,0,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99975 : Forces 14 118 13 [1,3,0,6,10,9,11,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step58334 : Forces 14 118 12 [1,3,0,6,10,9,11,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99973⟩, step99974⟩, True.intro⟩, step99975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99976 : Forces 14 118 13 [1,3,0,6,10,9,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99977 : Forces 14 118 13 [1,3,12,6,10,9,0,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step140808 : Forces 14 118 14 [1,3,0,6,10,9,12,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140809 : Forces 14 118 14 [1,3,13,6,10,9,12,11,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step140810 : Forces 14 118 14 [1,3,0,6,10,9,12,11,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140811 : Forces 14 118 14 [1,3,0,6,10,9,12,11,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step99978 : Forces 14 118 13 [1,3,0,6,10,9,12,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140810⟩, True.intro⟩, step140811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99979 : Forces 14 118 13 [1,3,0,6,10,9,0,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step99980 : Forces 14 118 13 [1,3,0,6,10,9,0,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step58335 : Forces 14 118 12 [1,3,0,6,10,9,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99978⟩, True.intro⟩, step99979⟩, True.intro⟩, step99980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58336 : Forces 14 118 12 [1,3,0,6,10,9,0,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step58337 : Forces 14 118 12 [1,3,0,6,10,9,0,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31667 : Forces 14 118 11 [1,3,0,6,10,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58334⟩, step58335⟩, step58336⟩, True.intro⟩, step58337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58338 : Forces 14 118 12 [1,3,0,6,0,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58339 : Forces 14 118 12 [1,3,11,6,0,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(2,p 0x365ad455321071a2948),(1,p 0x5ad655121071a2948)] ?_
  decide +kernel

theorem step99981 : Forces 14 118 13 [1,3,0,6,11,9,10,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step99982 : Forces 14 118 13 [1,3,12,6,11,9,10,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step140812 : Forces 14 118 14 [1,3,0,6,11,9,10,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140813 : Forces 14 118 14 [1,3,13,6,11,9,10,12,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step165269 : Forces 14 118 15 [1,3,0,6,11,9,10,12,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165270 : Forces 14 118 15 [1,3,14,6,11,9,10,12,13,8,0,5,2] [] Required := by
  refine collision 1 6 6 10 43 ?_
  decide +kernel

theorem step165271 : Forces 14 118 15 [1,3,0,6,11,9,10,12,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step140814 : Forces 14 118 14 [1,3,0,6,11,9,10,12,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step165269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140815 : Forces 14 118 14 [1,3,0,6,11,9,10,12,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99983 : Forces 14 118 13 [1,3,0,6,11,9,10,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140814⟩, True.intro⟩, step140815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99984 : Forces 14 118 13 [1,3,0,6,11,9,10,0,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99985 : Forces 14 118 13 [1,3,0,6,11,9,10,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58340 : Forces 14 118 12 [1,3,0,6,11,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99983⟩, step99984⟩, True.intro⟩, step99985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99986 : Forces 14 118 13 [1,3,0,6,0,9,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99987 : Forces 14 118 13 [1,3,12,6,0,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step99988 : Forces 14 118 13 [1,3,0,6,12,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step140816 : Forces 14 118 14 [1,3,0,6,0,9,10,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140817 : Forces 14 118 14 [1,3,13,6,0,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step140818 : Forces 14 118 14 [1,3,0,6,13,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step140819 : Forces 14 118 14 [1,3,0,6,0,9,10,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step99989 : Forces 14 118 13 [1,3,0,6,0,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step140816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140817⟩, True.intro⟩, step140818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99990 : Forces 14 118 13 [1,3,0,6,0,9,10,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58341 : Forces 14 118 12 [1,3,0,6,0,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99987⟩, True.intro⟩, step99988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99989⟩, True.intro⟩, step99990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58342 : Forces 14 118 12 [1,3,0,6,0,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step58343 : Forces 14 118 12 [1,3,0,6,0,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step31668 : Forces 14 118 11 [1,3,0,6,0,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58339⟩, True.intro⟩, step58340⟩, True.intro⟩, True.intro⟩, step58341⟩, step58342⟩, True.intro⟩, step58343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58344 : Forces 14 118 12 [1,3,0,6,0,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58345 : Forces 14 118 12 [1,3,11,6,0,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step99991 : Forces 14 118 13 [1,3,0,6,11,9,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step99992 : Forces 14 118 13 [1,3,12,6,11,9,0,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step140820 : Forces 14 118 14 [1,3,0,6,11,9,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step140821 : Forces 14 118 14 [1,3,13,6,11,9,12,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step140822 : Forces 14 118 14 [1,3,0,6,11,9,12,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140823 : Forces 14 118 14 [1,3,0,6,11,9,12,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step99993 : Forces 14 118 13 [1,3,0,6,11,9,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step140820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140822⟩, True.intro⟩, step140823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99994 : Forces 14 118 13 [1,3,0,6,11,9,0,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step99995 : Forces 14 118 13 [1,3,0,6,11,9,0,10,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58346 : Forces 14 118 12 [1,3,0,6,11,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99993⟩, True.intro⟩, step99994⟩, True.intro⟩, step99995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99996 : Forces 14 118 13 [1,3,0,6,0,9,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step99997 : Forces 14 118 13 [1,3,12,6,0,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step99998 : Forces 14 118 13 [1,3,0,6,12,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step99999 : Forces 14 118 13 [1,3,0,6,0,9,11,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step100000 : Forces 14 118 13 [1,3,0,6,0,9,11,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step58347 : Forces 14 118 12 [1,3,0,6,0,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step99996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99997⟩, True.intro⟩, step99998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99999⟩, True.intro⟩, step100000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100001 : Forces 14 118 13 [1,3,0,6,0,9,0,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step100002 : Forces 14 118 13 [1,3,12,6,0,9,0,10,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step100003 : Forces 14 118 13 [1,3,0,6,12,9,0,10,11,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100004 : Forces 14 118 13 [1,3,0,6,0,9,12,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100005 : Forces 14 118 13 [1,3,0,6,0,9,0,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58348 : Forces 14 118 12 [1,3,0,6,0,9,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step100001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100002⟩, True.intro⟩, step100003⟩, True.intro⟩, step100004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100006 : Forces 14 118 13 [1,3,0,6,0,9,0,10,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step100007 : Forces 14 118 13 [1,3,12,6,0,9,0,10,0,8,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step100008 : Forces 14 118 13 [1,3,0,6,12,9,0,10,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100009 : Forces 14 118 13 [1,3,0,6,0,9,12,10,0,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step100010 : Forces 14 118 13 [1,3,0,6,0,9,0,10,12,8,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58349 : Forces 14 118 12 [1,3,0,6,0,9,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step100006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100007⟩, True.intro⟩, step100008⟩, True.intro⟩, step100009⟩, True.intro⟩, step100010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31669 : Forces 14 118 11 [1,3,0,6,0,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step58344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58345⟩, True.intro⟩, step58346⟩, True.intro⟩, step58347⟩, True.intro⟩, step58348⟩, True.intro⟩, step58349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58350 : Forces 14 118 12 [1,3,0,6,0,9,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step58351 : Forces 14 118 12 [1,3,11,6,0,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x6ad64d11ce61a2948)] ?_
  decide +kernel

theorem step58352 : Forces 14 118 12 [1,3,0,6,11,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step100011 : Forces 14 118 13 [1,3,0,6,0,9,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100012 : Forces 14 118 13 [1,3,12,6,0,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step100013 : Forces 14 118 13 [1,3,0,6,12,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step140824 : Forces 14 118 14 [1,3,0,6,0,9,11,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140825 : Forces 14 118 14 [1,3,13,6,0,9,11,12,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step140826 : Forces 14 118 14 [1,3,0,6,13,9,11,12,10,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step140827 : Forces 14 118 14 [1,3,0,6,0,9,11,12,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100014 : Forces 14 118 13 [1,3,0,6,0,9,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step140824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140825⟩, True.intro⟩, step140826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100015 : Forces 14 118 13 [1,3,0,6,0,9,11,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step58353 : Forces 14 118 12 [1,3,0,6,0,9,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step100011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100012⟩, True.intro⟩, step100013⟩, True.intro⟩, True.intro⟩, step100014⟩, True.intro⟩, True.intro⟩, step100015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100016 : Forces 14 118 13 [1,3,0,6,0,9,0,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step100017 : Forces 14 118 13 [1,3,12,6,0,9,0,11,10,8,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step100018 : Forces 14 118 13 [1,3,0,6,12,9,0,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step100019 : Forces 14 118 13 [1,3,0,6,0,9,12,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100020 : Forces 14 118 13 [1,3,0,6,0,9,0,11,10,8,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58354 : Forces 14 118 12 [1,3,0,6,0,9,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step100016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100017⟩, True.intro⟩, step100018⟩, True.intro⟩, step100019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58355 : Forces 14 118 12 [1,3,0,6,0,9,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31670 : Forces 14 118 11 [1,3,0,6,0,9,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step58350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58351⟩, True.intro⟩, step58352⟩, True.intro⟩, step58353⟩, step58354⟩, True.intro⟩, True.intro⟩, step58355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31671 : Forces 14 118 11 [1,3,0,6,0,9,0,0,0,8,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17299 : Forces 14 118 10 [1,3,0,6,0,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31666⟩, True.intro⟩, step31667⟩, True.intro⟩, step31668⟩, step31669⟩, step31670⟩, True.intro⟩, step31671⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
