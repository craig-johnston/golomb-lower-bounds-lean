import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31966 : Forces 14 118 11 [1,3,0,0,6,0,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step31967 : Forces 14 118 11 [1,3,10,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step59292 : Forces 14 118 12 [1,3,0,10,6,0,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step59293 : Forces 14 118 12 [1,3,11,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step59294 : Forces 14 118 12 [1,3,0,10,6,11,0,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step101769 : Forces 14 118 13 [1,3,0,10,6,0,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101770 : Forces 14 118 13 [1,3,12,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step101771 : Forces 14 118 13 [1,3,0,10,6,12,11,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928388418420a2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step165822 : Forces 14 118 15 [1,3,0,10,6,0,11,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165823 : Forces 14 118 15 [1,3,14,10,6,0,11,12,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step185468 : Forces 14 118 18 [1,3,0,10,6,14,11,12,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185469 : Forces 14 118 18 [1,3,17,10,6,14,11,12,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step185470 : Forces 14 118 18 [1,3,0,10,6,14,11,12,9,17,8,5,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step182294 : Forces 14 118 17 [1,3,0,10,6,14,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176204 : Forces 14 118 16 [1,3,0,10,6,14,11,12,9,0,8,5,2] [] Required := by
  refine advance 3 5 ?_ step182294
  decide +kernel

theorem step165824 : Forces 14 118 15 [1,3,0,10,6,14,11,12,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176204
  decide +kernel

theorem step165825 : Forces 14 118 15 [1,3,0,10,6,0,11,12,9,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step142056 : Forces 14 118 14 [1,3,0,10,6,0,11,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165823⟩, True.intro⟩, True.intro⟩, step165824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101772 : Forces 14 118 13 [1,3,0,10,6,0,11,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142056
  decide +kernel

theorem step101773 : Forces 14 118 13 [1,3,0,10,6,0,11,0,9,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step59295 : Forces 14 118 12 [1,3,0,10,6,0,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101770⟩, True.intro⟩, True.intro⟩, step101771⟩, True.intro⟩, step101772⟩, True.intro⟩, step101773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101774 : Forces 14 118 13 [1,3,0,10,6,0,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step101775 : Forces 14 118 13 [1,3,12,10,6,0,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165826 : Forces 14 118 15 [1,3,0,10,6,12,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165827 : Forces 14 118 15 [1,3,14,10,6,12,0,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step185471 : Forces 14 118 18 [1,3,0,10,6,12,14,11,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185472 : Forces 14 118 18 [1,3,17,10,6,12,14,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185473 : Forces 14 118 18 [1,3,0,10,6,12,14,11,9,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182295 : Forces 14 118 17 [1,3,0,10,6,12,14,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176205 : Forces 14 118 16 [1,3,0,10,6,12,14,11,9,0,8,5,2] [] Required := by
  refine advance 3 5 ?_ step182295
  decide +kernel

theorem step165828 : Forces 14 118 15 [1,3,0,10,6,12,14,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176205
  decide +kernel

theorem step165829 : Forces 14 118 15 [1,3,0,10,6,12,0,11,9,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x990730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step142057 : Forces 14 118 14 [1,3,0,10,6,12,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165828⟩, True.intro⟩, True.intro⟩, step165829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101776 : Forces 14 118 13 [1,3,0,10,6,12,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142057
  decide +kernel

theorem step165830 : Forces 14 118 15 [1,3,0,10,6,0,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165831 : Forces 14 118 15 [1,3,14,10,6,0,12,11,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step165832 : Forces 14 118 15 [1,3,0,10,6,14,12,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165833 : Forces 14 118 15 [1,3,0,10,6,0,12,11,9,14,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step142058 : Forces 14 118 14 [1,3,0,10,6,0,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165831⟩, True.intro⟩, True.intro⟩, step165832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101777 : Forces 14 118 13 [1,3,0,10,6,0,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142058
  decide +kernel

theorem step101778 : Forces 14 118 13 [1,3,0,10,6,0,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59296 : Forces 14 118 12 [1,3,0,10,6,0,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101775⟩, True.intro⟩, True.intro⟩, step101776⟩, step101777⟩, True.intro⟩, True.intro⟩, step101778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59297 : Forces 14 118 12 [1,3,0,10,6,0,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d54c8314398834518828c2),(2,p 0x553447314318824418820c2),(2,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31968 : Forces 14 118 11 [1,3,0,10,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step59292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59293⟩, True.intro⟩, True.intro⟩, step59294⟩, step59295⟩, step59296⟩, True.intro⟩, step59297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59298 : Forces 14 118 12 [1,3,0,0,6,10,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step59299 : Forces 14 118 12 [1,3,11,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step59300 : Forces 14 118 12 [1,3,0,11,6,10,0,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step101779 : Forces 14 118 13 [1,3,0,0,6,10,11,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step101780 : Forces 14 118 13 [1,3,12,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165834 : Forces 14 118 15 [1,3,0,12,6,10,11,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165835 : Forces 14 118 15 [1,3,14,12,6,10,11,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step185474 : Forces 14 118 18 [1,3,0,12,6,10,11,14,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185475 : Forces 14 118 18 [1,3,17,12,6,10,11,14,9,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 35 ?_
  decide +kernel

theorem step185476 : Forces 14 118 18 [1,3,0,12,6,10,11,14,9,17,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step182296 : Forces 14 118 17 [1,3,0,12,6,10,11,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176206 : Forces 14 118 16 [1,3,0,12,6,10,11,14,9,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182296
  decide +kernel

theorem step165836 : Forces 14 118 15 [1,3,0,12,6,10,11,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176206
  decide +kernel

theorem step165837 : Forces 14 118 15 [1,3,0,12,6,10,11,0,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step142059 : Forces 14 118 14 [1,3,0,12,6,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165836⟩, True.intro⟩, step165837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101781 : Forces 14 118 13 [1,3,0,12,6,10,11,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142059
  decide +kernel

theorem step101782 : Forces 14 118 13 [1,3,0,0,6,10,11,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101783 : Forces 14 118 13 [1,3,0,0,6,10,11,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step59301 : Forces 14 118 12 [1,3,0,0,6,10,11,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101780⟩, step101781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101782⟩, True.intro⟩, step101783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101784 : Forces 14 118 13 [1,3,0,0,6,10,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step101785 : Forces 14 118 13 [1,3,12,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165838 : Forces 14 118 15 [1,3,0,12,6,10,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165839 : Forces 14 118 15 [1,3,14,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step185477 : Forces 14 118 18 [1,3,0,12,6,10,14,11,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185478 : Forces 14 118 18 [1,3,17,12,6,10,14,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step185479 : Forces 14 118 18 [1,3,0,12,6,10,14,11,9,17,8,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step182297 : Forces 14 118 17 [1,3,0,12,6,10,14,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step185477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176207 : Forces 14 118 16 [1,3,0,12,6,10,14,11,9,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step182297
  decide +kernel

theorem step165840 : Forces 14 118 15 [1,3,0,12,6,10,14,11,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176207
  decide +kernel

theorem step165841 : Forces 14 118 15 [1,3,0,12,6,10,0,11,9,14,8,5,2] [] Required := by
  refine priced 9997 [(833,p 0xa92730939439c834618830c2),(834,p 0x39ce)] ?_
  decide +kernel

theorem step142060 : Forces 14 118 14 [1,3,0,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165840⟩, True.intro⟩, True.intro⟩, step165841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101786 : Forces 14 118 13 [1,3,0,12,6,10,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142060
  decide +kernel

theorem step165842 : Forces 14 118 15 [1,3,0,0,6,10,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165843 : Forces 14 118 15 [1,3,14,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine priced 5 [(2,p 0xb5282108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step165844 : Forces 14 118 15 [1,3,0,14,6,10,12,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165845 : Forces 14 118 15 [1,3,0,0,6,10,12,11,9,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step142061 : Forces 14 118 14 [1,3,0,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165843⟩, step165844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101787 : Forces 14 118 13 [1,3,0,0,6,10,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142061
  decide +kernel

theorem step101788 : Forces 14 118 13 [1,3,0,0,6,10,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59302 : Forces 14 118 12 [1,3,0,0,6,10,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101785⟩, step101786⟩, True.intro⟩, True.intro⟩, step101787⟩, True.intro⟩, True.intro⟩, step101788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59303 : Forces 14 118 12 [1,3,0,0,6,10,0,0,9,11,8,5,2] [] Required := by
  refine priced 9999 [(593,p 0x5d324e610728f2c518828c2),(85,p 0x5d324e60e728d2c418820c2),(169,p 0x55324e60e728d24418820c2),(170,p 0x4d320e60e728d24418820c2),(169,p 0x2688e730b24318818c2),(424,p 0x2688e730b1c318818c2),(85,p 0x131ce71218c6)] ?_
  decide +kernel

theorem step31969 : Forces 14 118 11 [1,3,0,0,6,10,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step59298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59299⟩, step59300⟩, True.intro⟩, True.intro⟩, step59301⟩, step59302⟩, True.intro⟩, step59303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59304 : Forces 14 118 12 [1,3,0,0,6,0,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step59305 : Forces 14 118 12 [1,3,11,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step101789 : Forces 14 118 13 [1,3,0,11,6,0,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101790 : Forces 14 118 13 [1,3,12,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165846 : Forces 14 118 15 [1,3,0,11,6,12,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165847 : Forces 14 118 15 [1,3,14,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182298 : Forces 14 118 17 [1,3,0,11,6,12,10,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182299 : Forces 14 118 17 [1,3,16,11,6,12,10,14,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step182300 : Forces 14 118 17 [1,3,0,11,6,12,10,14,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176208 : Forces 14 118 16 [1,3,0,11,6,12,10,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165848 : Forces 14 118 15 [1,3,0,11,6,12,10,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176208
  decide +kernel

theorem step165849 : Forces 14 118 15 [1,3,0,11,6,12,10,0,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142062 : Forces 14 118 14 [1,3,0,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165848⟩, True.intro⟩, step165849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101791 : Forces 14 118 13 [1,3,0,11,6,12,10,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142062
  decide +kernel

theorem step165850 : Forces 14 118 15 [1,3,0,11,6,0,10,12,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165851 : Forces 14 118 15 [1,3,14,11,6,0,10,12,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165852 : Forces 14 118 15 [1,3,0,11,6,14,10,12,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165853 : Forces 14 118 15 [1,3,0,11,6,0,10,12,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step142063 : Forces 14 118 14 [1,3,0,11,6,0,10,12,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165851⟩, True.intro⟩, True.intro⟩, step165852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101792 : Forces 14 118 13 [1,3,0,11,6,0,10,12,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142063
  decide +kernel

theorem step101793 : Forces 14 118 13 [1,3,0,11,6,0,10,0,9,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step59306 : Forces 14 118 12 [1,3,0,11,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101790⟩, True.intro⟩, True.intro⟩, step101791⟩, True.intro⟩, step101792⟩, True.intro⟩, step101793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101794 : Forces 14 118 13 [1,3,0,0,6,11,10,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step101795 : Forces 14 118 13 [1,3,12,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165854 : Forces 14 118 15 [1,3,0,12,6,11,10,0,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165855 : Forces 14 118 15 [1,3,14,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step182301 : Forces 14 118 17 [1,3,0,12,6,11,10,14,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182302 : Forces 14 118 17 [1,3,16,12,6,11,10,14,9,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step182303 : Forces 14 118 17 [1,3,0,12,6,11,10,14,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176209 : Forces 14 118 16 [1,3,0,12,6,11,10,14,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165856 : Forces 14 118 15 [1,3,0,12,6,11,10,14,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176209
  decide +kernel

theorem step165857 : Forces 14 118 15 [1,3,0,12,6,11,10,0,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142064 : Forces 14 118 14 [1,3,0,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165856⟩, True.intro⟩, step165857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101796 : Forces 14 118 13 [1,3,0,12,6,11,10,0,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142064
  decide +kernel

theorem step101797 : Forces 14 118 13 [1,3,0,0,6,11,10,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101798 : Forces 14 118 13 [1,3,0,0,6,11,10,0,9,12,8,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step59307 : Forces 14 118 12 [1,3,0,0,6,11,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101795⟩, step101796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101797⟩, True.intro⟩, step101798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101799 : Forces 14 118 13 [1,3,0,0,6,0,10,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101800 : Forces 14 118 13 [1,3,12,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165858 : Forces 14 118 15 [1,3,0,12,6,0,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165859 : Forces 14 118 15 [1,3,14,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step165860 : Forces 14 118 15 [1,3,0,12,6,14,10,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step165861 : Forces 14 118 15 [1,3,0,12,6,0,10,11,9,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142065 : Forces 14 118 14 [1,3,0,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165859⟩, True.intro⟩, True.intro⟩, step165860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101801 : Forces 14 118 13 [1,3,0,12,6,0,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142065
  decide +kernel

theorem step165862 : Forces 14 118 15 [1,3,0,0,6,12,10,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165863 : Forces 14 118 15 [1,3,14,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step165864 : Forces 14 118 15 [1,3,0,14,6,12,10,11,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165865 : Forces 14 118 15 [1,3,0,0,6,12,10,11,9,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step142066 : Forces 14 118 14 [1,3,0,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165863⟩, step165864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101802 : Forces 14 118 13 [1,3,0,0,6,12,10,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142066
  decide +kernel

theorem step101803 : Forces 14 118 13 [1,3,0,0,6,0,10,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step59308 : Forces 14 118 12 [1,3,0,0,6,0,10,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101800⟩, step101801⟩, True.intro⟩, step101802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59309 : Forces 14 118 12 [1,3,0,0,6,0,10,0,9,11,8,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step31970 : Forces 14 118 11 [1,3,0,0,6,0,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step59304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59305⟩, step59306⟩, True.intro⟩, step59307⟩, True.intro⟩, step59308⟩, True.intro⟩, step59309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59310 : Forces 14 118 12 [1,3,0,0,6,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step59311 : Forces 14 118 12 [1,3,11,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step101804 : Forces 14 118 13 [1,3,0,11,6,0,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step101805 : Forces 14 118 13 [1,3,12,11,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165866 : Forces 14 118 15 [1,3,0,11,6,12,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165867 : Forces 14 118 15 [1,3,14,11,6,12,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step182304 : Forces 14 118 17 [1,3,0,11,6,12,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182305 : Forces 14 118 17 [1,3,16,11,6,12,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182306 : Forces 14 118 17 [1,3,0,11,6,12,14,10,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176210 : Forces 14 118 16 [1,3,0,11,6,12,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165868 : Forces 14 118 15 [1,3,0,11,6,12,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176210
  decide +kernel

theorem step165869 : Forces 14 118 15 [1,3,0,11,6,12,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142067 : Forces 14 118 14 [1,3,0,11,6,12,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165868⟩, True.intro⟩, True.intro⟩, step165869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101806 : Forces 14 118 13 [1,3,0,11,6,12,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142067
  decide +kernel

theorem step165870 : Forces 14 118 15 [1,3,0,11,6,0,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165871 : Forces 14 118 15 [1,3,14,11,6,0,12,10,9,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165872 : Forces 14 118 15 [1,3,0,11,6,14,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165873 : Forces 14 118 15 [1,3,0,11,6,0,12,10,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step142068 : Forces 14 118 14 [1,3,0,11,6,0,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165871⟩, True.intro⟩, True.intro⟩, step165872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101807 : Forces 14 118 13 [1,3,0,11,6,0,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142068
  decide +kernel

theorem step101808 : Forces 14 118 13 [1,3,0,11,6,0,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step59312 : Forces 14 118 12 [1,3,0,11,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101805⟩, True.intro⟩, True.intro⟩, step101806⟩, step101807⟩, True.intro⟩, True.intro⟩, step101808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101809 : Forces 14 118 13 [1,3,0,0,6,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step101810 : Forces 14 118 13 [1,3,12,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165874 : Forces 14 118 15 [1,3,0,12,6,11,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165875 : Forces 14 118 15 [1,3,14,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step182307 : Forces 14 118 17 [1,3,0,12,6,11,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182308 : Forces 14 118 17 [1,3,16,12,6,11,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182309 : Forces 14 118 17 [1,3,0,12,6,11,14,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176211 : Forces 14 118 16 [1,3,0,12,6,11,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165876 : Forces 14 118 15 [1,3,0,12,6,11,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176211
  decide +kernel

theorem step165877 : Forces 14 118 15 [1,3,0,12,6,11,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142069 : Forces 14 118 14 [1,3,0,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165876⟩, True.intro⟩, True.intro⟩, step165877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101811 : Forces 14 118 13 [1,3,0,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142069
  decide +kernel

theorem step165878 : Forces 14 118 15 [1,3,0,0,6,11,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165879 : Forces 14 118 15 [1,3,14,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step165880 : Forces 14 118 15 [1,3,0,14,6,11,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165881 : Forces 14 118 15 [1,3,0,0,6,11,12,10,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step142070 : Forces 14 118 14 [1,3,0,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165879⟩, step165880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101812 : Forces 14 118 13 [1,3,0,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142070
  decide +kernel

theorem step101813 : Forces 14 118 13 [1,3,0,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step59313 : Forces 14 118 12 [1,3,0,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101810⟩, step101811⟩, True.intro⟩, True.intro⟩, step101812⟩, True.intro⟩, True.intro⟩, step101813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101814 : Forces 14 118 13 [1,3,0,0,6,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101815 : Forces 14 118 13 [1,3,12,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165882 : Forces 14 118 15 [1,3,0,12,6,0,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165883 : Forces 14 118 15 [1,3,14,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step182310 : Forces 14 118 17 [1,3,0,12,6,14,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182311 : Forces 14 118 17 [1,3,16,12,6,14,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182312 : Forces 14 118 17 [1,3,0,12,6,14,11,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176212 : Forces 14 118 16 [1,3,0,12,6,14,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165884 : Forces 14 118 15 [1,3,0,12,6,14,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176212
  decide +kernel

theorem step165885 : Forces 14 118 15 [1,3,0,12,6,0,11,10,9,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142071 : Forces 14 118 14 [1,3,0,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165883⟩, True.intro⟩, True.intro⟩, step165884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101816 : Forces 14 118 13 [1,3,0,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142071
  decide +kernel

theorem step165886 : Forces 14 118 15 [1,3,0,0,6,12,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165887 : Forces 14 118 15 [1,3,14,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step182313 : Forces 14 118 17 [1,3,0,14,6,12,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182314 : Forces 14 118 17 [1,3,16,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step182315 : Forces 14 118 17 [1,3,0,14,6,12,11,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step176213 : Forces 14 118 16 [1,3,0,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step182313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165888 : Forces 14 118 15 [1,3,0,14,6,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176213
  decide +kernel

theorem step165889 : Forces 14 118 15 [1,3,0,0,6,12,11,10,9,14,8,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step142072 : Forces 14 118 14 [1,3,0,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step165886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165887⟩, step165888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101817 : Forces 14 118 13 [1,3,0,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142072
  decide +kernel

theorem step101818 : Forces 14 118 13 [1,3,0,0,6,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59314 : Forces 14 118 12 [1,3,0,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step101814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101815⟩, step101816⟩, True.intro⟩, step101817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59315 : Forces 14 118 12 [1,3,0,0,6,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31971 : Forces 14 118 11 [1,3,0,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step59310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59311⟩, step59312⟩, True.intro⟩, step59313⟩, step59314⟩, True.intro⟩, True.intro⟩, step59315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31972 : Forces 14 118 11 [1,3,0,0,6,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 10001 [(517,p 0xbaa990628f34518828c2),(62,p 0xaa6890628f2c518828c2),(27,p 0xaa688e628d2c518828c2),(418,p 0xaa688e628d24418820c2),(27,p 0x9a678e628d24418820c2),(10,p 0x9a278c628d1c318818c2),(99,p 0x9a278c628b1c318818c2),(275,p 0x9a278c62891c318818c2),(10,p 0x9a268c62891c318818c2),(79,p 0x4d134631448e18c4),(10,p 0x1144631848e18c4),(179,p 0x113c63182108)] ?_
  decide +kernel

theorem step17366 : Forces 14 118 10 [1,3,0,0,6,0,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step31966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31967⟩, step31968⟩, True.intro⟩, step31969⟩, step31970⟩, step31971⟩, True.intro⟩, step31972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17367 : Forces 14 118 10 [1,3,0,0,6,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step8379 : Forces 14 118 9 [1,3,0,0,0,6,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step8380 : Forces 14 118 9 [1,3,8,0,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54d11ce7162108)] ?_
  decide +kernel

theorem step17368 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step17369 : Forces 14 118 10 [1,3,9,8,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(1429,p 0x1b5d54d120e61a3148),(1428,p 0x195554cf1ce61a2948),(1429,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step31973 : Forces 14 118 11 [1,3,0,8,9,6,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c834518828c2),(2,p 0x6db5554c839839ca24418820c2),(2,p 0x36aa69a239cc1c318818c2)] ?_
  decide +kernel

theorem step31974 : Forces 14 118 11 [1,3,10,8,9,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c8),(2,p 0x6db5554c839839ca),(2,p 0x36aa69a239cc)] ?_
  decide +kernel

theorem step31975 : Forces 14 118 11 [1,3,0,8,9,6,10,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6db6d72907128308414420834618830c2),(834,p 0x32aa64210)] ?_
  decide +kernel

theorem step59316 : Forces 14 118 12 [1,3,0,8,9,6,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step59317 : Forces 14 118 12 [1,3,11,8,9,6,0,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59318 : Forces 14 118 12 [1,3,0,8,9,6,11,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step59319 : Forces 14 118 12 [1,3,0,8,9,6,0,10,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step59320 : Forces 14 118 12 [1,3,0,8,9,6,0,10,0,11,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(625,p 0x366ad46cb4a0a92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step101819 : Forces 14 118 13 [1,3,0,8,9,6,0,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101820 : Forces 14 118 13 [1,3,12,8,9,6,0,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101821 : Forces 14 118 13 [1,3,0,8,9,6,12,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step101822 : Forces 14 118 13 [1,3,0,8,9,6,0,10,12,0,11,5,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step101823 : Forces 14 118 13 [1,3,0,8,9,6,0,10,0,12,11,5,2] [] Required := by
  refine collision 3 6 9 11 23 ?_
  decide +kernel

theorem step59321 : Forces 14 118 12 [1,3,0,8,9,6,0,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step101819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101821⟩, True.intro⟩, step101822⟩, step101823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31976 : Forces 14 118 11 [1,3,0,8,9,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59318⟩, True.intro⟩, step59319⟩, step59320⟩, step59321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59322 : Forces 14 118 12 [1,3,0,8,9,6,0,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step59323 : Forces 14 118 12 [1,3,11,8,9,6,0,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59324 : Forces 14 118 12 [1,3,0,8,9,6,11,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step59325 : Forces 14 118 12 [1,3,0,8,9,6,0,11,10,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step59326 : Forces 14 118 12 [1,3,0,8,9,6,0,0,10,11,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0x366ad4356932a92730939441c834618830c2),(416,p 0x366ad435692ea92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step101824 : Forces 14 118 13 [1,3,0,8,9,6,0,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step101825 : Forces 14 118 13 [1,3,12,8,9,6,0,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101826 : Forces 14 118 13 [1,3,0,8,9,6,12,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step101827 : Forces 14 118 13 [1,3,0,8,9,6,0,12,10,0,11,5,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839441c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step101828 : Forces 14 118 13 [1,3,0,8,9,6,0,0,10,12,11,5,2] [] Required := by
  refine collision 3 6 9 11 23 ?_
  decide +kernel

theorem step59327 : Forces 14 118 12 [1,3,0,8,9,6,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step101824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101826⟩, step101827⟩, True.intro⟩, step101828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31977 : Forces 14 118 11 [1,3,0,8,9,6,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59324⟩, step59325⟩, True.intro⟩, step59326⟩, step59327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59328 : Forces 14 118 12 [1,3,0,8,9,6,0,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step59329 : Forces 14 118 12 [1,3,11,8,9,6,0,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59330 : Forces 14 118 12 [1,3,0,8,9,6,11,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step59331 : Forces 14 118 12 [1,3,0,8,9,6,0,11,0,10,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad46cd4a0a94730939441c834618830c2),(625,p 0x366ad46cb4a0a92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step59332 : Forces 14 118 12 [1,3,0,8,9,6,0,0,11,10,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x366ad4356936a94730939441c834618830c2),(625,p 0x366ad435692ea92730839441c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step101829 : Forces 14 118 13 [1,3,0,8,9,6,0,0,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdaea92730839439c834518828c2),(2,p 0x5554c839839ca24418820c2),(2,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step101830 : Forces 14 118 13 [1,3,12,8,9,6,0,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101831 : Forces 14 118 13 [1,3,0,8,9,6,12,0,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142073 : Forces 14 118 14 [1,3,0,8,9,6,0,12,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142074 : Forces 14 118 14 [1,3,13,8,9,6,0,12,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142075 : Forces 14 118 14 [1,3,0,8,9,6,13,12,0,10,11,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step142076 : Forces 14 118 14 [1,3,0,8,9,6,0,12,13,10,11,5,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step101832 : Forces 14 118 13 [1,3,0,8,9,6,0,12,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step142073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142075⟩, True.intro⟩, step142076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142077 : Forces 14 118 14 [1,3,0,8,9,6,0,0,12,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142078 : Forces 14 118 14 [1,3,13,8,9,6,0,0,12,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142079 : Forces 14 118 14 [1,3,0,8,9,6,13,0,12,10,11,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step165890 : Forces 14 118 15 [1,3,0,8,9,6,0,13,12,10,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step165891 : Forces 14 118 15 [1,3,14,8,9,6,0,13,12,10,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165892 : Forces 14 118 15 [1,3,0,8,9,6,14,13,12,10,11,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step142080 : Forces 14 118 14 [1,3,0,8,9,6,0,13,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step165890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101833 : Forces 14 118 13 [1,3,0,8,9,6,0,0,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step142077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142079⟩, step142080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59333 : Forces 14 118 12 [1,3,0,8,9,6,0,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step101829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101831⟩, step101832⟩, step101833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31978 : Forces 14 118 11 [1,3,0,8,9,6,0,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59330⟩, step59331⟩, step59332⟩, True.intro⟩, step59333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31979 : Forces 14 118 11 [1,3,0,8,9,6,0,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17370 : Forces 14 118 10 [1,3,0,8,9,6,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31975⟩, step31976⟩, step31977⟩, step31978⟩, step31979⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
