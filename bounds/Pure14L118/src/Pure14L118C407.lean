import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31630 : Forces 14 118 11 [1,3,0,6,0,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31631 : Forces 14 118 11 [1,3,10,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6db2d492a520e44f18a40a51852882942),(1,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step58248 : Forces 14 118 12 [1,3,0,6,10,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step58249 : Forces 14 118 12 [1,3,11,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step99826 : Forces 14 118 13 [1,3,0,6,10,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99827 : Forces 14 118 13 [1,3,12,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step99828 : Forces 14 118 13 [1,3,0,6,10,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99829 : Forces 14 118 13 [1,3,0,6,10,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step140676 : Forces 14 118 14 [1,3,0,6,10,11,9,0,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140677 : Forces 14 118 14 [1,3,13,6,10,11,9,0,8,0,12,5,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step140678 : Forces 14 118 14 [1,3,0,6,10,11,9,13,8,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step140679 : Forces 14 118 14 [1,3,0,6,10,11,9,0,8,13,12,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step99830 : Forces 14 118 13 [1,3,0,6,10,11,9,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step140676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140678⟩, True.intro⟩, step140679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58250 : Forces 14 118 12 [1,3,0,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99828⟩, True.intro⟩, step99829⟩, step99830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99831 : Forces 14 118 13 [1,3,0,6,10,0,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99832 : Forces 14 118 13 [1,3,12,6,10,0,9,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step99833 : Forces 14 118 13 [1,3,0,6,10,12,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step99834 : Forces 14 118 13 [1,3,0,6,10,0,9,11,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99835 : Forces 14 118 13 [1,3,0,6,10,0,9,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58251 : Forces 14 118 12 [1,3,0,6,10,0,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99832⟩, True.intro⟩, True.intro⟩, step99833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99834⟩, step99835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58252 : Forces 14 118 12 [1,3,0,6,10,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step58253 : Forces 14 118 12 [1,3,0,6,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31632 : Forces 14 118 11 [1,3,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58249⟩, True.intro⟩, True.intro⟩, step58250⟩, True.intro⟩, step58251⟩, True.intro⟩, step58252⟩, step58253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58254 : Forces 14 118 12 [1,3,0,6,0,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58255 : Forces 14 118 12 [1,3,11,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdaa529225081a2948),(1,p 0x2ea94a489420294a)] ?_
  decide +kernel

theorem step99836 : Forces 14 118 13 [1,3,0,6,11,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step99837 : Forces 14 118 13 [1,3,12,6,11,10,9,0,8,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step99838 : Forces 14 118 13 [1,3,0,6,11,10,9,12,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step99839 : Forces 14 118 13 [1,3,0,6,11,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step99840 : Forces 14 118 13 [1,3,0,6,11,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58256 : Forces 14 118 12 [1,3,0,6,11,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99838⟩, True.intro⟩, step99839⟩, step99840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58257 : Forces 14 118 12 [1,3,0,6,0,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step58258 : Forces 14 118 12 [1,3,0,6,0,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step99841 : Forces 14 118 13 [1,3,0,6,0,10,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99842 : Forces 14 118 13 [1,3,12,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99843 : Forces 14 118 13 [1,3,0,6,12,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140680 : Forces 14 118 14 [1,3,0,6,0,10,9,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140681 : Forces 14 118 14 [1,3,13,6,0,10,9,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140682 : Forces 14 118 14 [1,3,0,6,13,10,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step140683 : Forces 14 118 14 [1,3,0,6,0,10,9,12,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step99844 : Forces 14 118 13 [1,3,0,6,0,10,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140681⟩, True.intro⟩, step140682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99845 : Forces 14 118 13 [1,3,0,6,0,10,9,0,8,12,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58259 : Forces 14 118 12 [1,3,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step99841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99842⟩, True.intro⟩, step99843⟩, True.intro⟩, True.intro⟩, step99844⟩, True.intro⟩, step99845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31633 : Forces 14 118 11 [1,3,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58255⟩, True.intro⟩, step58256⟩, True.intro⟩, True.intro⟩, step58257⟩, True.intro⟩, step58258⟩, step58259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58260 : Forces 14 118 12 [1,3,0,6,0,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step58261 : Forces 14 118 12 [1,3,11,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a48a5208962948)] ?_
  decide +kernel

theorem step99846 : Forces 14 118 13 [1,3,0,6,11,0,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99847 : Forces 14 118 13 [1,3,12,6,11,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step140684 : Forces 14 118 14 [1,3,0,6,11,12,9,10,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140685 : Forces 14 118 14 [1,3,13,6,11,12,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step140686 : Forces 14 118 14 [1,3,0,6,11,12,9,10,8,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140687 : Forces 14 118 14 [1,3,0,6,11,12,9,10,8,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step99848 : Forces 14 118 13 [1,3,0,6,11,12,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step140684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140686⟩, step140687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99849 : Forces 14 118 13 [1,3,0,6,11,0,9,10,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step99850 : Forces 14 118 13 [1,3,0,6,11,0,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58262 : Forces 14 118 12 [1,3,0,6,11,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99847⟩, True.intro⟩, True.intro⟩, step99848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99849⟩, step99850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99851 : Forces 14 118 13 [1,3,0,6,0,11,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99852 : Forces 14 118 13 [1,3,12,6,0,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99853 : Forces 14 118 13 [1,3,0,6,12,11,9,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step99854 : Forces 14 118 13 [1,3,0,6,0,11,9,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step99855 : Forces 14 118 13 [1,3,0,6,0,11,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58263 : Forces 14 118 12 [1,3,0,6,0,11,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99852⟩, True.intro⟩, step99853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99854⟩, step99855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58264 : Forces 14 118 12 [1,3,0,6,0,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step58265 : Forces 14 118 12 [1,3,0,6,0,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31634 : Forces 14 118 11 [1,3,0,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58261⟩, True.intro⟩, step58262⟩, step58263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58264⟩, step58265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31635 : Forces 14 118 11 [1,3,0,6,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step58266 : Forces 14 118 12 [1,3,0,6,0,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step58267 : Forces 14 118 12 [1,3,11,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step58268 : Forces 14 118 12 [1,3,0,6,11,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step99856 : Forces 14 118 13 [1,3,0,6,0,11,9,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step99857 : Forces 14 118 13 [1,3,12,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140688 : Forces 14 118 14 [1,3,0,6,12,11,9,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step140689 : Forces 14 118 14 [1,3,13,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165259 : Forces 14 118 15 [1,3,0,6,12,11,9,13,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165260 : Forces 14 118 15 [1,3,14,6,12,11,9,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165261 : Forces 14 118 15 [1,3,0,6,12,11,9,13,8,14,10,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step140690 : Forces 14 118 14 [1,3,0,6,12,11,9,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step165259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140691 : Forces 14 118 14 [1,3,0,6,12,11,9,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step99858 : Forces 14 118 13 [1,3,0,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step140688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140690⟩, True.intro⟩, step140691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99859 : Forces 14 118 13 [1,3,0,6,0,11,9,12,8,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step99860 : Forces 14 118 13 [1,3,0,6,0,11,9,0,8,12,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step58269 : Forces 14 118 12 [1,3,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step99856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99857⟩, True.intro⟩, step99858⟩, True.intro⟩, True.intro⟩, step99859⟩, True.intro⟩, step99860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99861 : Forces 14 118 13 [1,3,0,6,0,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99862 : Forces 14 118 13 [1,3,12,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step140692 : Forces 14 118 14 [1,3,0,6,12,0,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140693 : Forces 14 118 14 [1,3,13,6,12,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step165262 : Forces 14 118 15 [1,3,0,6,12,13,9,11,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165263 : Forces 14 118 15 [1,3,14,6,12,13,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step165264 : Forces 14 118 15 [1,3,0,6,12,13,9,11,8,14,10,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step140694 : Forces 14 118 14 [1,3,0,6,12,13,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step165262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140695 : Forces 14 118 14 [1,3,0,6,12,0,9,11,8,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step99863 : Forces 14 118 13 [1,3,0,6,12,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step140692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140693⟩, True.intro⟩, True.intro⟩, step140694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140696 : Forces 14 118 14 [1,3,0,6,0,12,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140697 : Forces 14 118 14 [1,3,13,6,0,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step140698 : Forces 14 118 14 [1,3,0,6,13,12,9,11,8,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140699 : Forces 14 118 14 [1,3,0,6,0,12,9,11,8,13,10,5,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step99864 : Forces 14 118 13 [1,3,0,6,0,12,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step140696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140697⟩, True.intro⟩, step140698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99865 : Forces 14 118 13 [1,3,0,6,0,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step58270 : Forces 14 118 12 [1,3,0,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step99861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99862⟩, True.intro⟩, step99863⟩, step99864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58271 : Forces 14 118 12 [1,3,0,6,0,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step31636 : Forces 14 118 11 [1,3,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step58266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58267⟩, True.intro⟩, step58268⟩, step58269⟩, True.intro⟩, step58270⟩, True.intro⟩, step58271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17292 : Forces 14 118 10 [1,3,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31631⟩, True.intro⟩, step31632⟩, step31633⟩, True.intro⟩, step31634⟩, True.intro⟩, step31635⟩, step31636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31637 : Forces 14 118 11 [1,3,0,6,0,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step31638 : Forces 14 118 11 [1,3,10,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6db294914a41344d18a40a51852882942),(1,p 0xdaa52922948267962948)] ?_
  decide +kernel

theorem step58272 : Forces 14 118 12 [1,3,0,6,10,0,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58273 : Forces 14 118 12 [1,3,11,6,10,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step99866 : Forces 14 118 13 [1,3,0,6,10,11,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step99867 : Forces 14 118 13 [1,3,12,6,10,11,0,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step99868 : Forces 14 118 13 [1,3,0,6,10,11,12,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step99869 : Forces 14 118 13 [1,3,0,6,10,11,0,9,8,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step99870 : Forces 14 118 13 [1,3,0,6,10,11,0,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58274 : Forces 14 118 12 [1,3,0,6,10,11,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99868⟩, True.intro⟩, True.intro⟩, step99869⟩, step99870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99871 : Forces 14 118 13 [1,3,0,6,10,0,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step99872 : Forces 14 118 13 [1,3,12,6,10,0,11,9,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step99873 : Forces 14 118 13 [1,3,0,6,10,12,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step99874 : Forces 14 118 13 [1,3,0,6,10,0,11,9,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99875 : Forces 14 118 13 [1,3,0,6,10,0,11,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58275 : Forces 14 118 12 [1,3,0,6,10,0,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99872⟩, True.intro⟩, True.intro⟩, step99873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99874⟩, step99875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58276 : Forces 14 118 12 [1,3,0,6,10,0,0,9,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58277 : Forces 14 118 12 [1,3,0,6,10,0,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31639 : Forces 14 118 11 [1,3,0,6,10,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58273⟩, True.intro⟩, True.intro⟩, step58274⟩, step58275⟩, True.intro⟩, True.intro⟩, step58276⟩, step58277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58278 : Forces 14 118 12 [1,3,0,6,0,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step58279 : Forces 14 118 12 [1,3,11,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step58280 : Forces 14 118 12 [1,3,0,6,11,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step99876 : Forces 14 118 13 [1,3,0,6,0,10,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99877 : Forces 14 118 13 [1,3,12,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step99878 : Forces 14 118 13 [1,3,0,6,12,10,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step99879 : Forces 14 118 13 [1,3,0,6,0,10,11,9,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step99880 : Forces 14 118 13 [1,3,0,6,0,10,11,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58281 : Forces 14 118 12 [1,3,0,6,0,10,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99877⟩, True.intro⟩, step99878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99879⟩, step99880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99881 : Forces 14 118 13 [1,3,0,6,0,10,0,9,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99882 : Forces 14 118 13 [1,3,12,6,0,10,0,9,8,11,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5131ce61a3148)] ?_
  decide +kernel

theorem step99883 : Forces 14 118 13 [1,3,0,6,12,10,0,9,8,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step140700 : Forces 14 118 14 [1,3,0,6,0,10,12,9,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140701 : Forces 14 118 14 [1,3,13,6,0,10,12,9,8,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step140702 : Forces 14 118 14 [1,3,0,6,13,10,12,9,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step140703 : Forces 14 118 14 [1,3,0,6,0,10,12,9,8,11,13,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step99884 : Forces 14 118 13 [1,3,0,6,0,10,12,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step140700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140701⟩, True.intro⟩, step140702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99885 : Forces 14 118 13 [1,3,0,6,0,10,0,9,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step58282 : Forces 14 118 12 [1,3,0,6,0,10,0,9,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step99881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99882⟩, True.intro⟩, step99883⟩, True.intro⟩, step99884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99886 : Forces 14 118 13 [1,3,0,6,0,10,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step99887 : Forces 14 118 13 [1,3,12,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99888 : Forces 14 118 13 [1,3,0,6,12,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140704 : Forces 14 118 14 [1,3,0,6,0,10,12,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140705 : Forces 14 118 14 [1,3,13,6,0,10,12,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140706 : Forces 14 118 14 [1,3,0,6,13,10,12,9,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step140707 : Forces 14 118 14 [1,3,0,6,0,10,12,9,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step99889 : Forces 14 118 13 [1,3,0,6,0,10,12,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140705⟩, True.intro⟩, step140706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99890 : Forces 14 118 13 [1,3,0,6,0,10,0,9,8,12,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58283 : Forces 14 118 12 [1,3,0,6,0,10,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step99886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99887⟩, True.intro⟩, step99888⟩, True.intro⟩, step99889⟩, True.intro⟩, True.intro⟩, step99890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31640 : Forces 14 118 11 [1,3,0,6,0,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58279⟩, True.intro⟩, step58280⟩, True.intro⟩, step58281⟩, True.intro⟩, True.intro⟩, step58282⟩, step58283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58284 : Forces 14 118 12 [1,3,0,6,0,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step58285 : Forces 14 118 12 [1,3,11,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step58286 : Forces 14 118 12 [1,3,0,6,11,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step99891 : Forces 14 118 13 [1,3,0,6,0,11,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step99892 : Forces 14 118 13 [1,3,12,6,0,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step140708 : Forces 14 118 14 [1,3,0,6,12,11,10,9,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step140709 : Forces 14 118 14 [1,3,13,6,12,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step140710 : Forces 14 118 14 [1,3,0,6,12,11,10,9,8,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step140711 : Forces 14 118 14 [1,3,0,6,12,11,10,9,8,0,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step99893 : Forces 14 118 13 [1,3,0,6,12,11,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step140708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140710⟩, step140711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140712 : Forces 14 118 14 [1,3,0,6,0,11,10,9,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140713 : Forces 14 118 14 [1,3,13,6,0,11,10,9,8,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step140714 : Forces 14 118 14 [1,3,0,6,13,11,10,9,8,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140715 : Forces 14 118 14 [1,3,0,6,0,11,10,9,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step99894 : Forces 14 118 13 [1,3,0,6,0,11,10,9,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step140712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140713⟩, True.intro⟩, step140714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99895 : Forces 14 118 13 [1,3,0,6,0,11,10,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58287 : Forces 14 118 12 [1,3,0,6,0,11,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step99891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99892⟩, True.intro⟩, step99893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99894⟩, step99895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58288 : Forces 14 118 12 [1,3,0,6,0,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step99896 : Forces 14 118 13 [1,3,0,6,0,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step99897 : Forces 14 118 13 [1,3,12,6,0,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step99898 : Forces 14 118 13 [1,3,0,6,12,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step140716 : Forces 14 118 14 [1,3,0,6,0,12,10,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step140717 : Forces 14 118 14 [1,3,13,6,0,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step140718 : Forces 14 118 14 [1,3,0,6,13,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step140719 : Forces 14 118 14 [1,3,0,6,0,12,10,9,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step99899 : Forces 14 118 13 [1,3,0,6,0,12,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step140716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140717⟩, True.intro⟩, step140718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99900 : Forces 14 118 13 [1,3,0,6,0,0,10,9,8,12,11,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step58289 : Forces 14 118 12 [1,3,0,6,0,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step99896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99897⟩, True.intro⟩, step99898⟩, step99899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31641 : Forces 14 118 11 [1,3,0,6,0,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58285⟩, True.intro⟩, step58286⟩, step58287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58288⟩, step58289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58290 : Forces 14 118 12 [1,3,0,6,0,0,0,9,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step58291 : Forces 14 118 12 [1,3,11,6,0,0,0,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step58292 : Forces 14 118 12 [1,3,0,6,11,0,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step99901 : Forces 14 118 13 [1,3,0,6,0,11,0,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99902 : Forces 14 118 13 [1,3,12,6,0,11,0,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step99903 : Forces 14 118 13 [1,3,0,6,12,11,0,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step140720 : Forces 14 118 14 [1,3,0,6,0,11,12,9,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140721 : Forces 14 118 14 [1,3,13,6,0,11,12,9,8,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step140722 : Forces 14 118 14 [1,3,0,6,13,11,12,9,8,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step140723 : Forces 14 118 14 [1,3,0,6,0,11,12,9,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step99904 : Forces 14 118 13 [1,3,0,6,0,11,12,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step140720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140721⟩, True.intro⟩, step140722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99905 : Forces 14 118 13 [1,3,0,6,0,11,0,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58293 : Forces 14 118 12 [1,3,0,6,0,11,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step99901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99902⟩, True.intro⟩, step99903⟩, True.intro⟩, step99904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99906 : Forces 14 118 13 [1,3,0,6,0,0,11,9,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step99907 : Forces 14 118 13 [1,3,12,6,0,0,11,9,8,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step99908 : Forces 14 118 13 [1,3,0,6,12,0,11,9,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step140724 : Forces 14 118 14 [1,3,0,6,0,12,11,9,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140725 : Forces 14 118 14 [1,3,13,6,0,12,11,9,8,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step140726 : Forces 14 118 14 [1,3,0,6,13,12,11,9,8,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step140727 : Forces 14 118 14 [1,3,0,6,0,12,11,9,8,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step99909 : Forces 14 118 13 [1,3,0,6,0,12,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step140724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140725⟩, True.intro⟩, step140726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99910 : Forces 14 118 13 [1,3,0,6,0,0,11,9,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step58294 : Forces 14 118 12 [1,3,0,6,0,0,11,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step99906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99907⟩, True.intro⟩, step99908⟩, step99909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58295 : Forces 14 118 12 [1,3,0,6,0,0,0,9,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31642 : Forces 14 118 11 [1,3,0,6,0,0,0,9,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step58290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58291⟩, True.intro⟩, step58292⟩, step58293⟩, step58294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31643 : Forces 14 118 11 [1,3,0,6,0,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step17293 : Forces 14 118 10 [1,3,0,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31638⟩, True.intro⟩, step31639⟩, step31640⟩, step31641⟩, True.intro⟩, True.intro⟩, step31642⟩, step31643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31644 : Forces 14 118 11 [1,3,0,6,0,0,0,0,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa9a2394834518828c2),(2,p 0x6cd5a8aa689e314824418820c2),(2,p 0x356b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step31645 : Forces 14 118 11 [1,3,10,6,0,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad255544d18a40a51852882942)] ?_
  decide +kernel

theorem step31646 : Forces 14 118 11 [1,3,0,6,10,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step58296 : Forces 14 118 12 [1,3,0,6,0,10,0,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step58297 : Forces 14 118 12 [1,3,11,6,0,10,0,0,8,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step58298 : Forces 14 118 12 [1,3,0,6,11,10,0,0,8,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step58299 : Forces 14 118 12 [1,3,0,6,0,10,11,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step99911 : Forces 14 118 13 [1,3,0,6,0,10,0,11,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99912 : Forces 14 118 13 [1,3,12,6,0,10,0,11,8,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xd96b5131ce61a3148)] ?_
  decide +kernel

theorem step99913 : Forces 14 118 13 [1,3,0,6,12,10,0,11,8,9,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step140728 : Forces 14 118 14 [1,3,0,6,0,10,12,11,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140729 : Forces 14 118 14 [1,3,13,6,0,10,12,11,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step140730 : Forces 14 118 14 [1,3,0,6,13,10,12,11,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step140731 : Forces 14 118 14 [1,3,0,6,0,10,12,11,8,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step99914 : Forces 14 118 13 [1,3,0,6,0,10,12,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step140728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140729⟩, True.intro⟩, step140730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99915 : Forces 14 118 13 [1,3,0,6,0,10,0,11,8,9,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58300 : Forces 14 118 12 [1,3,0,6,0,10,0,11,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step99911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99912⟩, True.intro⟩, step99913⟩, True.intro⟩, step99914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58301 : Forces 14 118 12 [1,3,0,6,0,10,0,0,8,9,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step31647 : Forces 14 118 11 [1,3,0,6,0,10,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step58296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58297⟩, True.intro⟩, step58298⟩, True.intro⟩, step58299⟩, step58300⟩, True.intro⟩, True.intro⟩, step58301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31648 : Forces 14 118 11 [1,3,0,6,0,0,10,0,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step58302 : Forces 14 118 12 [1,3,0,6,0,0,0,10,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step58303 : Forces 14 118 12 [1,3,11,6,0,0,0,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step58304 : Forces 14 118 12 [1,3,0,6,11,0,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step99916 : Forces 14 118 13 [1,3,0,6,0,11,0,10,8,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step99917 : Forces 14 118 13 [1,3,12,6,0,11,0,10,8,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step99918 : Forces 14 118 13 [1,3,0,6,12,11,0,10,8,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step140732 : Forces 14 118 14 [1,3,0,6,0,11,12,10,8,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step140733 : Forces 14 118 14 [1,3,13,6,0,11,12,10,8,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step140734 : Forces 14 118 14 [1,3,0,6,13,11,12,10,8,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step140735 : Forces 14 118 14 [1,3,0,6,0,11,12,10,8,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step99919 : Forces 14 118 13 [1,3,0,6,0,11,12,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step140732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140733⟩, True.intro⟩, step140734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99920 : Forces 14 118 13 [1,3,0,6,0,11,0,10,8,9,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step58305 : Forces 14 118 12 [1,3,0,6,0,11,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step99916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99917⟩, True.intro⟩, step99918⟩, True.intro⟩, step99919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58306 : Forces 14 118 12 [1,3,0,6,0,0,11,10,8,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a499e39482c518828c2)] ?_
  decide +kernel

theorem step58307 : Forces 14 118 12 [1,3,0,6,0,0,0,10,8,9,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31649 : Forces 14 118 11 [1,3,0,6,0,0,0,10,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step58302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58303⟩, True.intro⟩, step58304⟩, step58305⟩, step58306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31650 : Forces 14 118 11 [1,3,0,6,0,0,0,0,8,9,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17294 : Forces 14 118 10 [1,3,0,6,0,0,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step31644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31645⟩, True.intro⟩, step31646⟩, step31647⟩, step31648⟩, step31649⟩, True.intro⟩, True.intro⟩, step31650⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
