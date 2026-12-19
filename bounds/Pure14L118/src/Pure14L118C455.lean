import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32239 : Forces 14 118 11 [1,3,0,0,0,6,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step32240 : Forces 14 118 11 [1,3,10,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step60234 : Forces 14 118 12 [1,3,0,10,0,6,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step60235 : Forces 14 118 12 [1,3,11,10,0,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103810 : Forces 14 118 13 [1,3,0,10,11,6,0,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103811 : Forces 14 118 13 [1,3,12,10,11,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166185 : Forces 14 118 15 [1,3,0,10,11,6,12,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166186 : Forces 14 118 15 [1,3,14,10,11,6,12,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step182449 : Forces 14 118 17 [1,3,0,10,11,6,12,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182450 : Forces 14 118 17 [1,3,16,10,11,6,12,14,9,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step182451 : Forces 14 118 17 [1,3,0,10,11,6,12,14,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step176480 : Forces 14 118 16 [1,3,0,10,11,6,12,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166187 : Forces 14 118 15 [1,3,0,10,11,6,12,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176480
  decide +kernel

theorem step166188 : Forces 14 118 15 [1,3,0,10,11,6,12,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143888 : Forces 14 118 14 [1,3,0,10,11,6,12,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166187⟩, True.intro⟩, step166188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103812 : Forces 14 118 13 [1,3,0,10,11,6,12,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143888
  decide +kernel

theorem step103813 : Forces 14 118 13 [1,3,0,10,11,6,0,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103814 : Forces 14 118 13 [1,3,0,10,11,6,0,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step60236 : Forces 14 118 12 [1,3,0,10,11,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103812⟩, step103813⟩, True.intro⟩, step103814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103815 : Forces 14 118 13 [1,3,0,10,0,6,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103816 : Forces 14 118 13 [1,3,12,10,0,6,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166189 : Forces 14 118 15 [1,3,0,10,12,6,11,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166190 : Forces 14 118 15 [1,3,14,10,12,6,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182452 : Forces 14 118 17 [1,3,0,10,12,6,11,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182453 : Forces 14 118 17 [1,3,16,10,12,6,11,14,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step182454 : Forces 14 118 17 [1,3,0,10,12,6,11,14,9,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176481 : Forces 14 118 16 [1,3,0,10,12,6,11,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166191 : Forces 14 118 15 [1,3,0,10,12,6,11,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176481
  decide +kernel

theorem step166192 : Forces 14 118 15 [1,3,0,10,12,6,11,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143889 : Forces 14 118 14 [1,3,0,10,12,6,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166191⟩, True.intro⟩, step166192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103817 : Forces 14 118 13 [1,3,0,10,12,6,11,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143889
  decide +kernel

theorem step166193 : Forces 14 118 15 [1,3,0,10,0,6,11,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166194 : Forces 14 118 15 [1,3,14,10,0,6,11,12,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182455 : Forces 14 118 17 [1,3,0,10,14,6,11,12,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182456 : Forces 14 118 17 [1,3,16,10,14,6,11,12,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step182457 : Forces 14 118 17 [1,3,0,10,14,6,11,12,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176482 : Forces 14 118 16 [1,3,0,10,14,6,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166195 : Forces 14 118 15 [1,3,0,10,14,6,11,12,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176482
  decide +kernel

theorem step166196 : Forces 14 118 15 [1,3,0,10,0,6,11,12,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step143890 : Forces 14 118 14 [1,3,0,10,0,6,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166194⟩, True.intro⟩, step166195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103818 : Forces 14 118 13 [1,3,0,10,0,6,11,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143890
  decide +kernel

theorem step103819 : Forces 14 118 13 [1,3,0,10,0,6,11,0,9,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60237 : Forces 14 118 12 [1,3,0,10,0,6,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103816⟩, True.intro⟩, step103817⟩, True.intro⟩, True.intro⟩, step103818⟩, True.intro⟩, step103819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103820 : Forces 14 118 13 [1,3,0,10,0,6,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103821 : Forces 14 118 13 [1,3,12,10,0,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166197 : Forces 14 118 15 [1,3,0,10,12,6,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166198 : Forces 14 118 15 [1,3,14,10,12,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step166199 : Forces 14 118 15 [1,3,0,10,12,6,14,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166200 : Forces 14 118 15 [1,3,0,10,12,6,0,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step143891 : Forces 14 118 14 [1,3,0,10,12,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166199⟩, True.intro⟩, True.intro⟩, step166200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103822 : Forces 14 118 13 [1,3,0,10,12,6,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143891
  decide +kernel

theorem step166201 : Forces 14 118 15 [1,3,0,10,0,6,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166202 : Forces 14 118 15 [1,3,14,10,0,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166203 : Forces 14 118 15 [1,3,0,10,14,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step166204 : Forces 14 118 15 [1,3,0,10,0,6,12,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step143892 : Forces 14 118 14 [1,3,0,10,0,6,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166202⟩, True.intro⟩, step166203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103823 : Forces 14 118 13 [1,3,0,10,0,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143892
  decide +kernel

theorem step103824 : Forces 14 118 13 [1,3,0,10,0,6,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step60238 : Forces 14 118 12 [1,3,0,10,0,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103821⟩, True.intro⟩, step103822⟩, True.intro⟩, step103823⟩, True.intro⟩, True.intro⟩, step103824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60239 : Forces 14 118 12 [1,3,0,10,0,6,0,0,9,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32241 : Forces 14 118 11 [1,3,0,10,0,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step60234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60235⟩, True.intro⟩, step60236⟩, True.intro⟩, step60237⟩, step60238⟩, True.intro⟩, step60239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60240 : Forces 14 118 12 [1,3,0,0,10,6,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step60241 : Forces 14 118 12 [1,3,11,0,10,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103825 : Forces 14 118 13 [1,3,0,11,10,6,0,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step103826 : Forces 14 118 13 [1,3,12,11,10,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166205 : Forces 14 118 15 [1,3,0,11,10,6,12,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166206 : Forces 14 118 15 [1,3,14,11,10,6,12,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step185523 : Forces 14 118 18 [1,3,0,11,10,6,12,14,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185524 : Forces 14 118 18 [1,3,17,11,10,6,12,14,9,0,8,5,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step185525 : Forces 14 118 18 [1,3,0,11,10,6,12,14,9,17,8,5,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step182458 : Forces 14 118 17 [1,3,0,11,10,6,12,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176483 : Forces 14 118 16 [1,3,0,11,10,6,12,14,9,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182458
  decide +kernel

theorem step166207 : Forces 14 118 15 [1,3,0,11,10,6,12,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176483
  decide +kernel

theorem step166208 : Forces 14 118 15 [1,3,0,11,10,6,12,0,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step143893 : Forces 14 118 14 [1,3,0,11,10,6,12,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166207⟩, True.intro⟩, step166208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103827 : Forces 14 118 13 [1,3,0,11,10,6,12,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143893
  decide +kernel

theorem step103828 : Forces 14 118 13 [1,3,0,11,10,6,0,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103829 : Forces 14 118 13 [1,3,0,11,10,6,0,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step60242 : Forces 14 118 12 [1,3,0,11,10,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103827⟩, step103828⟩, True.intro⟩, step103829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60243 : Forces 14 118 12 [1,3,0,0,10,6,11,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step103830 : Forces 14 118 13 [1,3,0,0,10,6,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step103831 : Forces 14 118 13 [1,3,12,0,10,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166209 : Forces 14 118 15 [1,3,0,12,10,6,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166210 : Forces 14 118 15 [1,3,14,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step166211 : Forces 14 118 15 [1,3,0,12,10,6,14,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166212 : Forces 14 118 15 [1,3,0,12,10,6,0,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step143894 : Forces 14 118 14 [1,3,0,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166211⟩, True.intro⟩, True.intro⟩, step166212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103832 : Forces 14 118 13 [1,3,0,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143894
  decide +kernel

theorem step166213 : Forces 14 118 15 [1,3,0,0,10,6,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166214 : Forces 14 118 15 [1,3,14,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step185526 : Forces 14 118 18 [1,3,0,14,10,6,12,11,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185527 : Forces 14 118 18 [1,3,17,14,10,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185528 : Forces 14 118 18 [1,3,0,14,10,6,12,11,9,17,8,5,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step182459 : Forces 14 118 17 [1,3,0,14,10,6,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176484 : Forces 14 118 16 [1,3,0,14,10,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182459
  decide +kernel

theorem step166215 : Forces 14 118 15 [1,3,0,14,10,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176484
  decide +kernel

theorem step166216 : Forces 14 118 15 [1,3,0,0,10,6,12,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step143895 : Forces 14 118 14 [1,3,0,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166214⟩, step166215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103833 : Forces 14 118 13 [1,3,0,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143895
  decide +kernel

theorem step103834 : Forces 14 118 13 [1,3,0,0,10,6,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step60244 : Forces 14 118 12 [1,3,0,0,10,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103831⟩, step103832⟩, True.intro⟩, True.intro⟩, step103833⟩, True.intro⟩, True.intro⟩, step103834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60245 : Forces 14 118 12 [1,3,0,0,10,6,0,0,9,11,8,5,2] [] Required := by
  refine priced 9999 [(593,p 0x5d324e610728f2c518828c2),(85,p 0x5d324e60e728d2c418820c2),(169,p 0x55324e60e728d24418820c2),(170,p 0x4d320e60e728d24418820c2),(169,p 0x2688e730b24318818c2),(424,p 0x2688e730b1c318818c2),(85,p 0x131ce71218c6)] ?_
  decide +kernel

theorem step32242 : Forces 14 118 11 [1,3,0,0,10,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step60240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60241⟩, step60242⟩, True.intro⟩, True.intro⟩, step60243⟩, step60244⟩, True.intro⟩, step60245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60246 : Forces 14 118 12 [1,3,0,0,0,6,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step60247 : Forces 14 118 12 [1,3,11,0,0,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103835 : Forces 14 118 13 [1,3,0,11,0,6,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103836 : Forces 14 118 13 [1,3,12,11,0,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166217 : Forces 14 118 15 [1,3,0,11,12,6,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step166218 : Forces 14 118 15 [1,3,14,11,12,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step166219 : Forces 14 118 15 [1,3,0,11,12,6,10,14,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step166220 : Forces 14 118 15 [1,3,0,11,12,6,10,0,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step143896 : Forces 14 118 14 [1,3,0,11,12,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166219⟩, True.intro⟩, step166220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103837 : Forces 14 118 13 [1,3,0,11,12,6,10,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143896
  decide +kernel

theorem step166221 : Forces 14 118 15 [1,3,0,11,0,6,10,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166222 : Forces 14 118 15 [1,3,14,11,0,6,10,12,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step166223 : Forces 14 118 15 [1,3,0,11,14,6,10,12,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166224 : Forces 14 118 15 [1,3,0,11,0,6,10,12,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step143897 : Forces 14 118 14 [1,3,0,11,0,6,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166222⟩, True.intro⟩, step166223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103838 : Forces 14 118 13 [1,3,0,11,0,6,10,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143897
  decide +kernel

theorem step103839 : Forces 14 118 13 [1,3,0,11,0,6,10,0,9,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60248 : Forces 14 118 12 [1,3,0,11,0,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103836⟩, True.intro⟩, step103837⟩, True.intro⟩, True.intro⟩, step103838⟩, True.intro⟩, step103839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60249 : Forces 14 118 12 [1,3,0,0,11,6,10,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step103840 : Forces 14 118 13 [1,3,0,0,0,6,10,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step103841 : Forces 14 118 13 [1,3,12,0,0,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166225 : Forces 14 118 15 [1,3,0,12,0,6,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166226 : Forces 14 118 15 [1,3,14,12,0,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step166227 : Forces 14 118 15 [1,3,0,12,14,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step166228 : Forces 14 118 15 [1,3,0,12,0,6,10,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143898 : Forces 14 118 14 [1,3,0,12,0,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166226⟩, True.intro⟩, step166227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103842 : Forces 14 118 13 [1,3,0,12,0,6,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143898
  decide +kernel

theorem step166229 : Forces 14 118 15 [1,3,0,0,12,6,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166230 : Forces 14 118 15 [1,3,14,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step185529 : Forces 14 118 18 [1,3,0,14,12,6,10,11,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185530 : Forces 14 118 18 [1,3,17,14,12,6,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185531 : Forces 14 118 18 [1,3,0,14,12,6,10,11,9,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182460 : Forces 14 118 17 [1,3,0,14,12,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176485 : Forces 14 118 16 [1,3,0,14,12,6,10,11,9,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step182460
  decide +kernel

theorem step166231 : Forces 14 118 15 [1,3,0,14,12,6,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176485
  decide +kernel

theorem step166232 : Forces 14 118 15 [1,3,0,0,12,6,10,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143899 : Forces 14 118 14 [1,3,0,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166230⟩, step166231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103843 : Forces 14 118 13 [1,3,0,0,12,6,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143899
  decide +kernel

theorem step103844 : Forces 14 118 13 [1,3,0,0,0,6,10,11,9,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step60250 : Forces 14 118 12 [1,3,0,0,0,6,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103841⟩, step103842⟩, step103843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60251 : Forces 14 118 12 [1,3,0,0,0,6,10,0,9,11,8,5,2] [] Required := by
  refine priced 9999 [(593,p 0x5c941c4a0c44f2c518828c2),(85,p 0x5c941c4a0c3cd2c418820c2),(169,p 0x54941c4a0c3cd24418820c2),(170,p 0x4c941c420c3cd24418820c2),(169,p 0x26420e34b24318818c2),(424,p 0x26420e34b1c318818c2),(85,p 0x942059218c6)] ?_
  decide +kernel

theorem step32243 : Forces 14 118 11 [1,3,0,0,0,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step60246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60247⟩, step60248⟩, step60249⟩, True.intro⟩, True.intro⟩, step60250⟩, True.intro⟩, step60251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60252 : Forces 14 118 12 [1,3,0,0,0,6,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step60253 : Forces 14 118 12 [1,3,11,0,0,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step103845 : Forces 14 118 13 [1,3,0,11,0,6,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step103846 : Forces 14 118 13 [1,3,12,11,0,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166233 : Forces 14 118 15 [1,3,0,11,12,6,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166234 : Forces 14 118 15 [1,3,14,11,12,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step182461 : Forces 14 118 17 [1,3,0,11,12,6,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182462 : Forces 14 118 17 [1,3,16,11,12,6,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182463 : Forces 14 118 17 [1,3,0,11,12,6,14,10,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176486 : Forces 14 118 16 [1,3,0,11,12,6,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166235 : Forces 14 118 15 [1,3,0,11,12,6,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176486
  decide +kernel

theorem step166236 : Forces 14 118 15 [1,3,0,11,12,6,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step143900 : Forces 14 118 14 [1,3,0,11,12,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166235⟩, True.intro⟩, True.intro⟩, step166236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103847 : Forces 14 118 13 [1,3,0,11,12,6,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143900
  decide +kernel

theorem step166237 : Forces 14 118 15 [1,3,0,11,0,6,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166238 : Forces 14 118 15 [1,3,14,11,0,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step166239 : Forces 14 118 15 [1,3,0,11,14,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166240 : Forces 14 118 15 [1,3,0,11,0,6,12,10,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step143901 : Forces 14 118 14 [1,3,0,11,0,6,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166238⟩, True.intro⟩, step166239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103848 : Forces 14 118 13 [1,3,0,11,0,6,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143901
  decide +kernel

theorem step103849 : Forces 14 118 13 [1,3,0,11,0,6,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step60254 : Forces 14 118 12 [1,3,0,11,0,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103846⟩, True.intro⟩, step103847⟩, True.intro⟩, step103848⟩, True.intro⟩, True.intro⟩, step103849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103850 : Forces 14 118 13 [1,3,0,0,11,6,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step103851 : Forces 14 118 13 [1,3,12,0,11,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166241 : Forces 14 118 15 [1,3,0,12,11,6,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166242 : Forces 14 118 15 [1,3,14,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step182464 : Forces 14 118 17 [1,3,0,12,11,6,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182465 : Forces 14 118 17 [1,3,16,12,11,6,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182466 : Forces 14 118 17 [1,3,0,12,11,6,14,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176487 : Forces 14 118 16 [1,3,0,12,11,6,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166243 : Forces 14 118 15 [1,3,0,12,11,6,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176487
  decide +kernel

theorem step166244 : Forces 14 118 15 [1,3,0,12,11,6,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step143902 : Forces 14 118 14 [1,3,0,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166243⟩, True.intro⟩, True.intro⟩, step166244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103852 : Forces 14 118 13 [1,3,0,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143902
  decide +kernel

theorem step166245 : Forces 14 118 15 [1,3,0,0,11,6,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166246 : Forces 14 118 15 [1,3,14,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step166247 : Forces 14 118 15 [1,3,0,14,11,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166248 : Forces 14 118 15 [1,3,0,0,11,6,12,10,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143903 : Forces 14 118 14 [1,3,0,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166246⟩, step166247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103853 : Forces 14 118 13 [1,3,0,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143903
  decide +kernel

theorem step103854 : Forces 14 118 13 [1,3,0,0,11,6,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step60255 : Forces 14 118 12 [1,3,0,0,11,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103851⟩, step103852⟩, True.intro⟩, True.intro⟩, step103853⟩, True.intro⟩, True.intro⟩, step103854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103855 : Forces 14 118 13 [1,3,0,0,0,6,11,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step103856 : Forces 14 118 13 [1,3,12,0,0,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166249 : Forces 14 118 15 [1,3,0,12,0,6,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166250 : Forces 14 118 15 [1,3,14,12,0,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step182467 : Forces 14 118 17 [1,3,0,12,14,6,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182468 : Forces 14 118 17 [1,3,16,12,14,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182469 : Forces 14 118 17 [1,3,0,12,14,6,11,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176488 : Forces 14 118 16 [1,3,0,12,14,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166251 : Forces 14 118 15 [1,3,0,12,14,6,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176488
  decide +kernel

theorem step166252 : Forces 14 118 15 [1,3,0,12,0,6,11,10,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step143904 : Forces 14 118 14 [1,3,0,12,0,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166250⟩, True.intro⟩, step166251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103857 : Forces 14 118 13 [1,3,0,12,0,6,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143904
  decide +kernel

theorem step166253 : Forces 14 118 15 [1,3,0,0,12,6,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166254 : Forces 14 118 15 [1,3,14,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step182470 : Forces 14 118 17 [1,3,0,14,12,6,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182471 : Forces 14 118 17 [1,3,16,14,12,6,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182472 : Forces 14 118 17 [1,3,0,14,12,6,11,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step176489 : Forces 14 118 16 [1,3,0,14,12,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166255 : Forces 14 118 15 [1,3,0,14,12,6,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176489
  decide +kernel

theorem step166256 : Forces 14 118 15 [1,3,0,0,12,6,11,10,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step143905 : Forces 14 118 14 [1,3,0,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step166253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166254⟩, step166255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103858 : Forces 14 118 13 [1,3,0,0,12,6,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step143905
  decide +kernel

theorem step103859 : Forces 14 118 13 [1,3,0,0,0,6,11,10,9,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step60256 : Forces 14 118 12 [1,3,0,0,0,6,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step103855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103856⟩, step103857⟩, step103858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60257 : Forces 14 118 12 [1,3,0,0,0,6,0,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32244 : Forces 14 118 11 [1,3,0,0,0,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step60252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60253⟩, step60254⟩, step60255⟩, True.intro⟩, step60256⟩, True.intro⟩, True.intro⟩, step60257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32245 : Forces 14 118 11 [1,3,0,0,0,6,0,0,9,10,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0xbaa49cc44f34518828c2),(62,p 0xaa641cc44f2c518828c2),(27,p 0xaa641cc3cd2c518828c2),(418,p 0xaa641cc3cd24418820c2),(27,p 0x9a639cc3cd24418820c2),(10,p 0x9a239cc34d1c318818c2),(99,p 0x9a239cc34b1c318818c2),(275,p 0x9a239cc3491c318818c2),(10,p 0x2641ce3491c318818c2),(79,p 0x1320e71a48e18c4),(10,p 0x1120e71648e18c4),(179,p 0x111ce7162108)] ?_
  decide +kernel

theorem step17422 : Forces 14 118 10 [1,3,0,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step32239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32240⟩, step32241⟩, step32242⟩, True.intro⟩, step32243⟩, step32244⟩, True.intro⟩, step32245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17423 : Forces 14 118 10 [1,3,0,0,0,6,0,0,0,9,8,5,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step8388 : Forces 14 118 9 [1,3,0,0,0,0,6,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step8389 : Forces 14 118 9 [1,3,8,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84206962108)] ?_
  decide +kernel

theorem step17424 : Forces 14 118 10 [1,3,0,8,0,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c9a2394834518828c2),(2,p 0x1b6d554941c89e314824418820c2),(2,p 0x6d54d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step17425 : Forces 14 118 10 [1,3,9,8,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x36baa992838f3452902946),(1,p 0x36aaa990838f3452902946),(1,p 0x1b5554c841c7962948)] ?_
  decide +kernel

theorem step32246 : Forces 14 118 11 [1,3,0,8,9,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32247 : Forces 14 118 11 [1,3,10,8,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step60258 : Forces 14 118 12 [1,3,0,8,9,10,6,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step60259 : Forces 14 118 12 [1,3,11,8,9,10,6,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step60260 : Forces 14 118 12 [1,3,0,8,9,10,6,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step103860 : Forces 14 118 13 [1,3,0,8,9,10,6,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step103861 : Forces 14 118 13 [1,3,12,8,9,10,6,0,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step103862 : Forces 14 118 13 [1,3,0,8,9,10,6,12,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step103863 : Forces 14 118 13 [1,3,0,8,9,10,6,0,11,12,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103864 : Forces 14 118 13 [1,3,0,8,9,10,6,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60261 : Forces 14 118 12 [1,3,0,8,9,10,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step103860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103862⟩, True.intro⟩, step103863⟩, step103864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103865 : Forces 14 118 13 [1,3,0,8,9,10,6,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step103866 : Forces 14 118 13 [1,3,12,8,9,10,6,0,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step103867 : Forces 14 118 13 [1,3,0,8,9,10,6,12,0,11,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(278,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step103868 : Forces 14 118 13 [1,3,0,8,9,10,6,0,12,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step103869 : Forces 14 118 13 [1,3,0,8,9,10,6,0,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60262 : Forces 14 118 12 [1,3,0,8,9,10,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103867⟩, step103868⟩, True.intro⟩, step103869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60263 : Forces 14 118 12 [1,3,0,8,9,10,6,0,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32248 : Forces 14 118 11 [1,3,0,8,9,10,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60260⟩, step60261⟩, step60262⟩, step60263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60264 : Forces 14 118 12 [1,3,0,8,9,0,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step60265 : Forces 14 118 12 [1,3,11,8,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step60266 : Forces 14 118 12 [1,3,0,8,9,11,6,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step103870 : Forces 14 118 13 [1,3,0,8,9,0,6,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step103871 : Forces 14 118 13 [1,3,12,8,9,0,6,10,11,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step103872 : Forces 14 118 13 [1,3,0,8,9,12,6,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step103873 : Forces 14 118 13 [1,3,0,8,9,0,6,10,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step103874 : Forces 14 118 13 [1,3,0,8,9,0,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step60267 : Forces 14 118 12 [1,3,0,8,9,0,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step103870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103871⟩, True.intro⟩, True.intro⟩, step103872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103873⟩, step103874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103875 : Forces 14 118 13 [1,3,0,8,9,0,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step103876 : Forces 14 118 13 [1,3,12,8,9,0,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step143906 : Forces 14 118 14 [1,3,0,8,9,12,6,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step143907 : Forces 14 118 14 [1,3,13,8,9,12,6,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step143908 : Forces 14 118 14 [1,3,0,8,9,12,6,10,13,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step143909 : Forces 14 118 14 [1,3,0,8,9,12,6,10,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103877 : Forces 14 118 13 [1,3,0,8,9,12,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step143906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143908⟩, True.intro⟩, step143909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103878 : Forces 14 118 13 [1,3,0,8,9,0,6,10,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step103879 : Forces 14 118 13 [1,3,0,8,9,0,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step60268 : Forces 14 118 12 [1,3,0,8,9,0,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step103875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103876⟩, True.intro⟩, True.intro⟩, step103877⟩, True.intro⟩, True.intro⟩, step103878⟩, True.intro⟩, step103879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60269 : Forces 14 118 12 [1,3,0,8,9,0,6,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32249 : Forces 14 118 11 [1,3,0,8,9,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60265⟩, True.intro⟩, True.intro⟩, step60266⟩, True.intro⟩, True.intro⟩, step60267⟩, step60268⟩, step60269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60270 : Forces 14 118 12 [1,3,0,8,9,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60271 : Forces 14 118 12 [1,3,11,8,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step60272 : Forces 14 118 12 [1,3,0,8,9,11,6,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step60273 : Forces 14 118 12 [1,3,0,8,9,0,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step60274 : Forces 14 118 12 [1,3,0,8,9,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step103880 : Forces 14 118 13 [1,3,0,8,9,0,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103881 : Forces 14 118 13 [1,3,12,8,9,0,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103882 : Forces 14 118 13 [1,3,0,8,9,12,6,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103883 : Forces 14 118 13 [1,3,0,8,9,0,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step103884 : Forces 14 118 13 [1,3,0,8,9,0,6,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60275 : Forces 14 118 12 [1,3,0,8,9,0,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step103880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103881⟩, True.intro⟩, True.intro⟩, step103882⟩, True.intro⟩, step103883⟩, True.intro⟩, step103884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32250 : Forces 14 118 11 [1,3,0,8,9,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60271⟩, True.intro⟩, True.intro⟩, step60272⟩, True.intro⟩, step60273⟩, True.intro⟩, step60274⟩, step60275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60276 : Forces 14 118 12 [1,3,0,8,9,0,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60277 : Forces 14 118 12 [1,3,11,8,9,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step60278 : Forces 14 118 12 [1,3,0,8,9,11,6,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step60279 : Forces 14 118 12 [1,3,0,8,9,0,6,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step60280 : Forces 14 118 12 [1,3,0,8,9,0,6,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step103885 : Forces 14 118 13 [1,3,0,8,9,0,6,0,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103886 : Forces 14 118 13 [1,3,12,8,9,0,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step103887 : Forces 14 118 13 [1,3,0,8,9,12,6,0,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step103888 : Forces 14 118 13 [1,3,0,8,9,0,6,12,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step103889 : Forces 14 118 13 [1,3,0,8,9,0,6,0,12,10,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60281 : Forces 14 118 12 [1,3,0,8,9,0,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step103885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103886⟩, True.intro⟩, True.intro⟩, step103887⟩, True.intro⟩, step103888⟩, step103889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32251 : Forces 14 118 11 [1,3,0,8,9,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60277⟩, True.intro⟩, True.intro⟩, step60278⟩, True.intro⟩, step60279⟩, step60280⟩, True.intro⟩, step60281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32252 : Forces 14 118 11 [1,3,0,8,9,0,6,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17426 : Forces 14 118 10 [1,3,0,8,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32247⟩, True.intro⟩, True.intro⟩, step32248⟩, True.intro⟩, step32249⟩, step32250⟩, step32251⟩, step32252⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
