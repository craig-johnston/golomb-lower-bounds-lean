import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28935 : Forces 14 118 11 [1,3,0,0,0,0,5,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step28936 : Forces 14 118 11 [1,3,10,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e58841842082102),(1,p 0xa94a49321071e5922106),(1,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step53451 : Forces 14 118 12 [1,3,0,10,0,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step53452 : Forces 14 118 12 [1,3,11,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92903 : Forces 14 118 13 [1,3,0,10,11,0,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92904 : Forces 14 118 13 [1,3,12,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92905 : Forces 14 118 13 [1,3,0,10,11,12,5,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92906 : Forces 14 118 13 [1,3,0,10,11,0,5,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92907 : Forces 14 118 13 [1,3,0,10,11,0,5,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step53453 : Forces 14 118 12 [1,3,0,10,11,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step92903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92904⟩, True.intro⟩, True.intro⟩, step92905⟩, True.intro⟩, step92906⟩, True.intro⟩, step92907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92908 : Forces 14 118 13 [1,3,0,10,0,11,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92909 : Forces 14 118 13 [1,3,12,10,0,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136129 : Forces 14 118 14 [1,3,0,10,12,11,5,0,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136130 : Forces 14 118 14 [1,3,13,10,12,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162568 : Forces 14 118 15 [1,3,0,10,12,11,5,13,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162569 : Forces 14 118 15 [1,3,14,10,12,11,5,13,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162570 : Forces 14 118 15 [1,3,0,10,12,11,5,13,7,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step136131 : Forces 14 118 14 [1,3,0,10,12,11,5,13,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step162568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136132 : Forces 14 118 14 [1,3,0,10,12,11,5,0,7,13,9,6,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step92910 : Forces 14 118 13 [1,3,0,10,12,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step136129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136131⟩, True.intro⟩, step136132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92911 : Forces 14 118 13 [1,3,0,10,0,11,5,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92912 : Forces 14 118 13 [1,3,0,10,0,11,5,0,7,12,9,6,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53454 : Forces 14 118 12 [1,3,0,10,0,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step92908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92909⟩, True.intro⟩, step92910⟩, True.intro⟩, True.intro⟩, step92911⟩, True.intro⟩, step92912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92913 : Forces 14 118 13 [1,3,0,10,0,0,5,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92914 : Forces 14 118 13 [1,3,12,10,0,0,5,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136133 : Forces 14 118 14 [1,3,0,10,12,0,5,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136134 : Forces 14 118 14 [1,3,13,10,12,0,5,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136135 : Forces 14 118 14 [1,3,0,10,12,13,5,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136136 : Forces 14 118 14 [1,3,0,10,12,0,5,11,7,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step92915 : Forces 14 118 13 [1,3,0,10,12,0,5,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step136133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136134⟩, True.intro⟩, True.intro⟩, step136135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92916 : Forces 14 118 13 [1,3,0,10,0,12,5,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92917 : Forces 14 118 13 [1,3,0,10,0,0,5,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step53455 : Forces 14 118 12 [1,3,0,10,0,0,5,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step92913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92914⟩, True.intro⟩, step92915⟩, step92916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53456 : Forces 14 118 12 [1,3,0,10,0,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step28937 : Forces 14 118 11 [1,3,0,10,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step53451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53452⟩, True.intro⟩, step53453⟩, step53454⟩, True.intro⟩, step53455⟩, True.intro⟩, step53456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53457 : Forces 14 118 12 [1,3,0,0,10,0,5,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53458 : Forces 14 118 12 [1,3,11,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step92918 : Forces 14 118 13 [1,3,0,11,10,0,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step92919 : Forces 14 118 13 [1,3,12,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step92920 : Forces 14 118 13 [1,3,0,11,10,12,5,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92921 : Forces 14 118 13 [1,3,0,11,10,0,5,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92922 : Forces 14 118 13 [1,3,0,11,10,0,5,0,7,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step53459 : Forces 14 118 12 [1,3,0,11,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step92918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92919⟩, True.intro⟩, True.intro⟩, step92920⟩, True.intro⟩, step92921⟩, True.intro⟩, step92922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92923 : Forces 14 118 13 [1,3,0,0,10,11,5,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step92924 : Forces 14 118 13 [1,3,12,0,10,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136137 : Forces 14 118 14 [1,3,0,12,10,11,5,0,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step136138 : Forces 14 118 14 [1,3,13,12,10,11,5,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162571 : Forces 14 118 15 [1,3,0,12,10,11,5,13,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step162572 : Forces 14 118 15 [1,3,14,12,10,11,5,13,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162573 : Forces 14 118 15 [1,3,0,12,10,11,5,13,7,14,9,6,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step136139 : Forces 14 118 14 [1,3,0,12,10,11,5,13,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step162571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136140 : Forces 14 118 14 [1,3,0,12,10,11,5,0,7,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step92925 : Forces 14 118 13 [1,3,0,12,10,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step136137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136139⟩, True.intro⟩, step136140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92926 : Forces 14 118 13 [1,3,0,0,10,11,5,12,7,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step92927 : Forces 14 118 13 [1,3,0,0,10,11,5,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step53460 : Forces 14 118 12 [1,3,0,0,10,11,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step92923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92924⟩, step92925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92926⟩, True.intro⟩, step92927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92928 : Forces 14 118 13 [1,3,0,0,10,0,5,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step92929 : Forces 14 118 13 [1,3,12,0,10,0,5,11,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136141 : Forces 14 118 14 [1,3,0,12,10,0,5,11,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136142 : Forces 14 118 14 [1,3,13,12,10,0,5,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136143 : Forces 14 118 14 [1,3,0,12,10,13,5,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136144 : Forces 14 118 14 [1,3,0,12,10,0,5,11,7,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step92930 : Forces 14 118 13 [1,3,0,12,10,0,5,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step136141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136142⟩, True.intro⟩, True.intro⟩, step136143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92931 : Forces 14 118 13 [1,3,0,0,10,12,5,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step92932 : Forces 14 118 13 [1,3,0,0,10,0,5,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step53461 : Forces 14 118 12 [1,3,0,0,10,0,5,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step92928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92929⟩, step92930⟩, True.intro⟩, step92931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53462 : Forces 14 118 12 [1,3,0,0,10,0,5,0,7,11,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x54a41c890628f2c518828c2),(834,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step28938 : Forces 14 118 11 [1,3,0,0,10,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step53457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53458⟩, step53459⟩, True.intro⟩, step53460⟩, True.intro⟩, step53461⟩, True.intro⟩, step53462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28939 : Forces 14 118 11 [1,3,0,0,0,10,5,0,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28940 : Forces 14 118 11 [1,3,0,0,0,0,5,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step28941 : Forces 14 118 11 [1,3,0,0,0,0,5,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step15393 : Forces 14 118 10 [1,3,0,0,0,0,5,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step28935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28936⟩, step28937⟩, step28938⟩, step28939⟩, True.intro⟩, step28940⟩, True.intro⟩, step28941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15394 : Forces 14 118 10 [1,3,0,0,0,0,5,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step28942 : Forces 14 118 11 [1,3,9,0,0,0,5,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step28943 : Forces 14 118 11 [1,3,9,10,0,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd5a8baa520e4cf1ca40a51852882942),(715,p 0xd96b5154c841c7962948),(357,p 0xd96b51544841c7962948),(714,p 0x16b59544841c7962948)] ?_
  decide +kernel

theorem step53463 : Forces 14 118 12 [1,3,9,0,10,0,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step53464 : Forces 14 118 12 [1,3,9,11,10,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step53465 : Forces 14 118 12 [1,3,9,0,10,11,5,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step53466 : Forces 14 118 12 [1,3,9,0,10,0,5,11,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step162574 : Forces 14 118 15 [1,3,9,0,10,0,5,0,11,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162575 : Forces 14 118 15 [1,3,9,14,10,0,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c73143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step174460 : Forces 14 118 16 [1,3,9,0,10,14,5,0,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174461 : Forces 14 118 16 [1,3,9,15,10,14,5,0,11,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step181201 : Forces 14 118 17 [1,3,9,0,10,14,5,15,11,7,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181202 : Forces 14 118 17 [1,3,9,16,10,14,5,15,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step181203 : Forces 14 118 17 [1,3,9,0,10,14,5,15,11,7,16,6,2] [] Required := by
  refine collision 4 6 10 13 24 ?_
  decide +kernel

theorem step174462 : Forces 14 118 16 [1,3,9,0,10,14,5,15,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step181201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174463 : Forces 14 118 16 [1,3,9,0,10,14,5,0,11,7,15,6,2] [] Required := by
  refine priced 9 [(1,p 0xa94838841868a41852082902)] ?_
  decide +kernel

theorem step162576 : Forces 14 118 15 [1,3,9,0,10,14,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174462⟩, True.intro⟩, True.intro⟩, step174463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174464 : Forces 14 118 16 [1,3,9,0,10,0,5,14,11,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174465 : Forces 14 118 16 [1,3,9,15,10,0,5,14,11,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step174466 : Forces 14 118 16 [1,3,9,0,10,15,5,14,11,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step174467 : Forces 14 118 16 [1,3,9,0,10,0,5,14,11,7,15,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step162577 : Forces 14 118 15 [1,3,9,0,10,0,5,14,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step174464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174465⟩, True.intro⟩, step174466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162578 : Forces 14 118 15 [1,3,9,0,10,0,5,0,11,7,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step136145 : Forces 14 118 14 [1,3,9,0,10,0,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step162574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162575⟩, True.intro⟩, step162576⟩, True.intro⟩, step162577⟩, True.intro⟩, True.intro⟩, step162578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92933 : Forces 14 118 13 [1,3,9,0,10,0,5,0,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136145
  decide +kernel

theorem step53467 : Forces 14 118 12 [1,3,9,0,10,0,5,0,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step92933
  decide +kernel

theorem step53468 : Forces 14 118 12 [1,3,9,0,10,0,5,0,0,7,11,6,2] [] Required := by
  refine priced 9998 [(588,p 0xdaa520e44831468a41852082902),(588,p 0xaa6420e3c731458841842082102),(1177,p 0x2a89083873182108),(588,p 0x2689083873182108)] ?_
  decide +kernel

theorem step28944 : Forces 14 118 11 [1,3,9,0,10,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53464⟩, True.intro⟩, step53465⟩, True.intro⟩, step53466⟩, step53467⟩, True.intro⟩, step53468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28945 : Forces 14 118 11 [1,3,9,0,0,10,5,0,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5932108162108)] ?_
  decide +kernel

theorem step28946 : Forces 14 118 11 [1,3,9,0,0,0,5,10,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a46962108)] ?_
  decide +kernel

theorem step53469 : Forces 14 118 12 [1,3,9,0,0,0,5,0,10,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step53470 : Forces 14 118 12 [1,3,9,11,0,0,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4cf18a40a51852882942),(1,p 0x21081e294a)] ?_
  decide +kernel

theorem step162579 : Forces 14 118 15 [1,3,9,0,11,0,5,0,10,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162580 : Forces 14 118 15 [1,3,9,14,11,0,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c73143188),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step174468 : Forces 14 118 16 [1,3,9,0,11,14,5,0,10,7,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174469 : Forces 14 118 16 [1,3,9,15,11,14,5,0,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step174470 : Forces 14 118 16 [1,3,9,0,11,14,5,15,10,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step174471 : Forces 14 118 16 [1,3,9,0,11,14,5,0,10,7,15,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step162581 : Forces 14 118 15 [1,3,9,0,11,14,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step174468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174470⟩, True.intro⟩, True.intro⟩, step174471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162582 : Forces 14 118 15 [1,3,9,0,11,0,5,14,10,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244731468a41852082902)] ?_
  decide +kernel

theorem step162583 : Forces 14 118 15 [1,3,9,0,11,0,5,0,10,7,14,6,2] [] Required := by
  refine priced 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x99083873182108)] ?_
  decide +kernel

theorem step136146 : Forces 14 118 14 [1,3,9,0,11,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step162579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162580⟩, True.intro⟩, step162581⟩, True.intro⟩, step162582⟩, True.intro⟩, True.intro⟩, step162583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92934 : Forces 14 118 13 [1,3,9,0,11,0,5,0,10,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step136146
  decide +kernel

theorem step53471 : Forces 14 118 12 [1,3,9,0,11,0,5,0,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step92934
  decide +kernel

theorem step53472 : Forces 14 118 12 [1,3,9,0,0,11,5,0,10,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step53473 : Forces 14 118 12 [1,3,9,0,0,0,5,11,10,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50c5a49a268a41852082902),(1,p 0xd9ab50b5a499e58a41842082102),(1,p 0xb5ac7962108)] ?_
  decide +kernel

theorem step53474 : Forces 14 118 12 [1,3,9,0,0,0,5,0,10,7,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28947 : Forces 14 118 11 [1,3,9,0,0,0,5,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step53469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53470⟩, step53471⟩, step53472⟩, True.intro⟩, step53473⟩, True.intro⟩, True.intro⟩, step53474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28948 : Forces 14 118 11 [1,3,9,0,0,0,5,0,0,7,10,6,2] [] Required := by
  refine priced 10002 [(714,p 0x174c841c79e58841842082102),(715,p 0x1744841c79e58841842082102),(714,p 0x1544841c79a2108),(1428,p 0x1544841c6962108),(715,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step15395 : Forces 14 118 10 [1,3,9,0,0,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28943⟩, step28944⟩, step28945⟩, True.intro⟩, step28946⟩, step28947⟩, True.intro⟩, step28948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28949 : Forces 14 118 11 [1,3,0,9,0,0,5,0,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28950 : Forces 14 118 11 [1,3,10,9,0,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd5a8baa520e4cf1ca40a51852882942),(715,p 0xd96b5154c841c7962948),(357,p 0xd96b51544841c7962948),(714,p 0x16b59544841c7962948)] ?_
  decide +kernel

theorem step28951 : Forces 14 118 11 [1,3,0,9,10,0,5,0,0,7,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step53475 : Forces 14 118 12 [1,3,0,9,0,10,5,0,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53476 : Forces 14 118 12 [1,3,11,9,0,10,5,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53477 : Forces 14 118 12 [1,3,0,9,11,10,5,0,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step92935 : Forces 14 118 13 [1,3,0,9,0,10,5,11,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92936 : Forces 14 118 13 [1,3,12,9,0,10,5,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92937 : Forces 14 118 13 [1,3,0,9,12,10,5,11,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step92938 : Forces 14 118 13 [1,3,0,9,0,10,5,11,12,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step92939 : Forces 14 118 13 [1,3,0,9,0,10,5,11,0,7,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step53478 : Forces 14 118 12 [1,3,0,9,0,10,5,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92936⟩, True.intro⟩, step92937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92938⟩, True.intro⟩, step92939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92940 : Forces 14 118 13 [1,3,0,9,0,10,5,0,11,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92941 : Forces 14 118 13 [1,3,12,9,0,10,5,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92942 : Forces 14 118 13 [1,3,0,9,12,10,5,0,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92943 : Forces 14 118 13 [1,3,0,9,0,10,5,12,11,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step92944 : Forces 14 118 13 [1,3,0,9,0,10,5,0,11,7,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step53479 : Forces 14 118 12 [1,3,0,9,0,10,5,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step92940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92941⟩, True.intro⟩, step92942⟩, True.intro⟩, True.intro⟩, step92943⟩, True.intro⟩, True.intro⟩, step92944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53480 : Forces 14 118 12 [1,3,0,9,0,10,5,0,0,7,11,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28952 : Forces 14 118 11 [1,3,0,9,0,10,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53476⟩, True.intro⟩, step53477⟩, True.intro⟩, True.intro⟩, step53478⟩, step53479⟩, True.intro⟩, step53480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53481 : Forces 14 118 12 [1,3,0,9,0,0,5,10,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53482 : Forces 14 118 12 [1,3,11,9,0,0,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step92945 : Forces 14 118 13 [1,3,0,9,11,0,5,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step92946 : Forces 14 118 13 [1,3,12,9,11,0,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92947 : Forces 14 118 13 [1,3,0,9,11,12,5,10,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step92948 : Forces 14 118 13 [1,3,0,9,11,0,5,10,12,7,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x1b356a1ab48c5a05ace4c831439882c518828c2),(833,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step92949 : Forces 14 118 13 [1,3,0,9,11,0,5,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step53483 : Forces 14 118 12 [1,3,0,9,11,0,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92946⟩, True.intro⟩, True.intro⟩, step92947⟩, True.intro⟩, True.intro⟩, step92948⟩, True.intro⟩, step92949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92950 : Forces 14 118 13 [1,3,0,9,0,11,5,10,0,7,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step92951 : Forces 14 118 13 [1,3,12,9,0,11,5,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92952 : Forces 14 118 13 [1,3,0,9,12,11,5,10,0,7,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e2c418820c2)] ?_
  decide +kernel

theorem step92953 : Forces 14 118 13 [1,3,0,9,0,11,5,10,12,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad435692239482c518828c2),(444,p 0x366ad42d691e314824418820c2),(222,p 0x1b2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step92954 : Forces 14 118 13 [1,3,0,9,0,11,5,10,0,7,12,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2e5250292722394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53484 : Forces 14 118 12 [1,3,0,9,0,11,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step92950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92951⟩, True.intro⟩, step92952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92953⟩, True.intro⟩, step92954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53485 : Forces 14 118 12 [1,3,0,9,0,0,5,10,11,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a49a239482c518828c2),(1,p 0xd9ab50b5a499e31482c418820c2)] ?_
  decide +kernel

theorem step53486 : Forces 14 118 12 [1,3,0,9,0,0,5,10,0,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step28953 : Forces 14 118 11 [1,3,0,9,0,0,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step53481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53482⟩, True.intro⟩, step53483⟩, step53484⟩, True.intro⟩, True.intro⟩, step53485⟩, True.intro⟩, step53486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28954 : Forces 14 118 11 [1,3,0,9,0,0,5,0,10,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step28955 : Forces 14 118 11 [1,3,0,9,0,0,5,0,0,7,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step15396 : Forces 14 118 10 [1,3,0,9,0,0,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step28949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28950⟩, True.intro⟩, step28951⟩, step28952⟩, True.intro⟩, step28953⟩, step28954⟩, True.intro⟩, step28955⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
