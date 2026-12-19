import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34746 : Forces 13 101 9 [1,4,0,3,0,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step34747 : Forces 13 101 9 [1,4,8,3,0,0,6,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step34748 : Forces 13 101 9 [1,4,0,3,8,0,6,0,7,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step34749 : Forces 13 101 9 [1,4,0,3,0,8,6,0,7,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74171 : Forces 13 101 10 [1,4,0,3,0,0,6,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step74172 : Forces 13 101 10 [1,4,9,3,0,0,6,8,7,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step74173 : Forces 13 101 10 [1,4,0,3,9,0,6,8,7,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step74174 : Forces 13 101 10 [1,4,0,3,0,9,6,8,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step74175 : Forces 13 101 10 [1,4,0,3,0,0,6,8,7,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step133839 : Forces 13 101 11 [1,4,0,3,0,0,6,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step133840 : Forces 13 101 11 [1,4,10,3,0,0,6,8,7,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step133841 : Forces 13 101 11 [1,4,0,3,10,0,6,8,7,0,9,2] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e54931449883c618830c2),(8,p 0xc98a48c520528e4c831441882c518828c2),(2,p 0x5ca524318c2c418820c2)] ?_
  decide +kernel

theorem step302018 : Forces 13 101 13 [1,4,0,3,0,10,6,8,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302019 : Forces 13 101 13 [1,4,12,3,0,10,6,8,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step302020 : Forces 13 101 13 [1,4,0,3,12,10,6,8,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step302021 : Forces 13 101 13 [1,4,0,3,0,10,6,8,7,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step209782 : Forces 13 101 12 [1,4,0,3,0,10,6,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step302018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302019⟩, True.intro⟩, step302020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133842 : Forces 13 101 11 [1,4,0,3,0,10,6,8,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209782
  decide +kernel

theorem step133843 : Forces 13 101 11 [1,4,0,3,0,0,6,8,7,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step74176 : Forces 13 101 10 [1,4,0,3,0,0,6,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step133839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133840⟩, True.intro⟩, step133841⟩, step133842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34750 : Forces 13 101 9 [1,4,0,3,0,0,6,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step74171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74172⟩, True.intro⟩, step74173⟩, step74174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74175⟩, step74176⟩, True.intro⟩
  decide +kernel

theorem step34751 : Forces 13 101 9 [1,4,0,3,0,0,6,0,7,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74177 : Forces 13 101 10 [1,4,0,3,0,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74178 : Forces 13 101 10 [1,4,9,3,0,0,6,0,7,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c841c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step209783 : Forces 13 101 12 [1,4,0,3,9,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step209784 : Forces 13 101 12 [1,4,11,3,9,0,6,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step376457 : Forces 13 101 14 [1,4,0,3,9,11,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376458 : Forces 13 101 14 [1,4,13,3,9,11,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step376459 : Forces 13 101 14 [1,4,0,3,9,11,6,13,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step376460 : Forces 13 101 14 [1,4,0,3,9,11,6,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step302022 : Forces 13 101 13 [1,4,0,3,9,11,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step376457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376459⟩, True.intro⟩, step376460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209785 : Forces 13 101 12 [1,4,0,3,9,11,6,0,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step302022
  decide +kernel

theorem step209786 : Forces 13 101 12 [1,4,0,3,9,0,6,11,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step376461 : Forces 13 101 14 [1,4,0,3,9,0,6,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376462 : Forces 13 101 14 [1,4,13,3,9,0,6,0,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376463 : Forces 13 101 14 [1,4,0,3,9,13,6,0,7,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step376464 : Forces 13 101 14 [1,4,0,3,9,0,6,13,7,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step302023 : Forces 13 101 13 [1,4,0,3,9,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step376461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376462⟩, True.intro⟩, True.intro⟩, step376463⟩, True.intro⟩, step376464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209787 : Forces 13 101 12 [1,4,0,3,9,0,6,0,7,11,8,2] [] Required := by
  refine advance 3 5 ?_ step302023
  decide +kernel

theorem step133844 : Forces 13 101 11 [1,4,0,3,9,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step209783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209784⟩, True.intro⟩, True.intro⟩, step209785⟩, True.intro⟩, step209786⟩, True.intro⟩, step209787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74179 : Forces 13 101 10 [1,4,0,3,9,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133844
  decide +kernel

theorem step209788 : Forces 13 101 12 [1,4,0,3,0,9,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209789 : Forces 13 101 12 [1,4,11,3,0,9,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step302024 : Forces 13 101 13 [1,4,0,3,11,9,6,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302025 : Forces 13 101 13 [1,4,12,3,11,9,6,0,7,0,8,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step302026 : Forces 13 101 13 [1,4,0,3,11,9,6,12,7,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step302027 : Forces 13 101 13 [1,4,0,3,11,9,6,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step209790 : Forces 13 101 12 [1,4,0,3,11,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step302024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302026⟩, True.intro⟩, step302027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302028 : Forces 13 101 13 [1,4,0,3,0,9,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302029 : Forces 13 101 13 [1,4,12,3,0,9,6,11,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302030 : Forces 13 101 13 [1,4,0,3,12,9,6,11,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step302031 : Forces 13 101 13 [1,4,0,3,0,9,6,11,7,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step209791 : Forces 13 101 12 [1,4,0,3,0,9,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step302028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302029⟩, True.intro⟩, step302030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302032 : Forces 13 101 13 [1,4,0,3,0,9,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302033 : Forces 13 101 13 [1,4,12,3,0,9,6,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302034 : Forces 13 101 13 [1,4,0,3,12,9,6,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302035 : Forces 13 101 13 [1,4,0,3,0,9,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209792 : Forces 13 101 12 [1,4,0,3,0,9,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step302032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302033⟩, True.intro⟩, step302034⟩, True.intro⟩, True.intro⟩, step302035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133845 : Forces 13 101 11 [1,4,0,3,0,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step209788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209789⟩, True.intro⟩, step209790⟩, True.intro⟩, True.intro⟩, step209791⟩, True.intro⟩, step209792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74180 : Forces 13 101 10 [1,4,0,3,0,9,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133845
  decide +kernel

theorem step209793 : Forces 13 101 12 [1,4,0,3,0,0,6,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step209794 : Forces 13 101 12 [1,4,11,3,0,0,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step209795 : Forces 13 101 12 [1,4,0,3,11,0,6,9,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step302036 : Forces 13 101 13 [1,4,0,3,0,11,6,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302037 : Forces 13 101 13 [1,4,12,3,0,11,6,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302038 : Forces 13 101 13 [1,4,0,3,12,11,6,9,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step302039 : Forces 13 101 13 [1,4,0,3,0,11,6,9,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step209796 : Forces 13 101 12 [1,4,0,3,0,11,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step302036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302037⟩, True.intro⟩, step302038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209797 : Forces 13 101 12 [1,4,0,3,0,0,6,9,7,11,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step133846 : Forces 13 101 11 [1,4,0,3,0,0,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step209793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209794⟩, True.intro⟩, step209795⟩, step209796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74181 : Forces 13 101 10 [1,4,0,3,0,0,6,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133846
  decide +kernel

theorem step209798 : Forces 13 101 12 [1,4,0,3,0,0,6,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step209799 : Forces 13 101 12 [1,4,11,3,0,0,6,0,7,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302040 : Forces 13 101 13 [1,4,0,3,11,0,6,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302041 : Forces 13 101 13 [1,4,12,3,11,0,6,0,7,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302042 : Forces 13 101 13 [1,4,0,3,11,12,6,0,7,9,8,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step302043 : Forces 13 101 13 [1,4,0,3,11,0,6,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step209800 : Forces 13 101 12 [1,4,0,3,11,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step302040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302041⟩, True.intro⟩, True.intro⟩, step302042⟩, True.intro⟩, step302043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209801 : Forces 13 101 12 [1,4,0,3,0,11,6,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step209802 : Forces 13 101 12 [1,4,0,3,0,0,6,11,7,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step133847 : Forces 13 101 11 [1,4,0,3,0,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step209798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209799⟩, True.intro⟩, step209800⟩, step209801⟩, True.intro⟩, step209802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74182 : Forces 13 101 10 [1,4,0,3,0,0,6,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133847
  decide +kernel

theorem step34752 : Forces 13 101 9 [1,4,0,3,0,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step74177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74178⟩, True.intro⟩, step74179⟩, step74180⟩, True.intro⟩, step74181⟩, True.intro⟩, step74182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15481 : Forces 13 101 8 [1,4,0,3,0,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step34746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34747⟩, True.intro⟩, step34748⟩, step34749⟩, True.intro⟩, step34750⟩, True.intro⟩, step34751⟩, step34752⟩, True.intro⟩
  decide +kernel

theorem step34753 : Forces 13 101 9 [1,4,0,3,0,0,6,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step34754 : Forces 13 101 9 [1,4,8,3,0,0,6,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step74183 : Forces 13 101 10 [1,4,0,3,8,0,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74184 : Forces 13 101 10 [1,4,9,3,8,0,6,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step74185 : Forces 13 101 10 [1,4,0,3,8,9,6,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d46552907128308414420834518828c2),(1,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step74186 : Forces 13 101 10 [1,4,0,3,8,0,6,9,0,7,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step74187 : Forces 13 101 10 [1,4,0,3,8,0,6,0,9,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step74188 : Forces 13 101 10 [1,4,0,3,8,0,6,0,0,7,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step34755 : Forces 13 101 9 [1,4,0,3,8,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step74183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74184⟩, True.intro⟩, True.intro⟩, step74185⟩, True.intro⟩, step74186⟩, step74187⟩, True.intro⟩, step74188⟩, True.intro⟩
  decide +kernel

theorem step74189 : Forces 13 101 10 [1,4,0,3,0,8,6,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74190 : Forces 13 101 10 [1,4,9,3,0,8,6,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133848 : Forces 13 101 11 [1,4,0,3,9,8,6,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step133849 : Forces 13 101 11 [1,4,10,3,9,8,6,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step133850 : Forces 13 101 11 [1,4,0,3,9,8,6,10,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133851 : Forces 13 101 11 [1,4,0,3,9,8,6,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step133852 : Forces 13 101 11 [1,4,0,3,9,8,6,0,0,7,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step74191 : Forces 13 101 10 [1,4,0,3,9,8,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step133848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133850⟩, step133851⟩, True.intro⟩, step133852⟩, True.intro⟩
  decide +kernel

theorem step133853 : Forces 13 101 11 [1,4,0,3,0,8,6,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133854 : Forces 13 101 11 [1,4,10,3,0,8,6,9,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133855 : Forces 13 101 11 [1,4,0,3,10,8,6,9,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133856 : Forces 13 101 11 [1,4,0,3,0,8,6,9,10,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step209803 : Forces 13 101 12 [1,4,0,3,0,8,6,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209804 : Forces 13 101 12 [1,4,11,3,0,8,6,9,0,7,10,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209805 : Forces 13 101 12 [1,4,0,3,11,8,6,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step209806 : Forces 13 101 12 [1,4,0,3,0,8,6,9,11,7,10,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step133857 : Forces 13 101 11 [1,4,0,3,0,8,6,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step209803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209804⟩, True.intro⟩, step209805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74192 : Forces 13 101 10 [1,4,0,3,0,8,6,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step133853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133854⟩, True.intro⟩, step133855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133856⟩, True.intro⟩, step133857⟩, True.intro⟩
  decide +kernel

theorem step74193 : Forces 13 101 10 [1,4,0,3,0,8,6,0,9,7,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step133858 : Forces 13 101 11 [1,4,0,3,0,8,6,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step133859 : Forces 13 101 11 [1,4,10,3,0,8,6,0,0,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step133860 : Forces 13 101 11 [1,4,0,3,10,8,6,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step133861 : Forces 13 101 11 [1,4,0,3,0,8,6,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step133862 : Forces 13 101 11 [1,4,0,3,0,8,6,0,10,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74194 : Forces 13 101 10 [1,4,0,3,0,8,6,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step133858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133859⟩, True.intro⟩, step133860⟩, True.intro⟩, True.intro⟩, step133861⟩, step133862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34756 : Forces 13 101 9 [1,4,0,3,0,8,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step74189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74190⟩, True.intro⟩, step74191⟩, True.intro⟩, True.intro⟩, step74192⟩, step74193⟩, True.intro⟩, step74194⟩, True.intro⟩
  decide +kernel

theorem step74195 : Forces 13 101 10 [1,4,0,3,0,0,6,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74196 : Forces 13 101 10 [1,4,9,3,0,0,6,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step74197 : Forces 13 101 10 [1,4,0,3,9,0,6,8,0,7,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step133863 : Forces 13 101 11 [1,4,0,3,0,9,6,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133864 : Forces 13 101 11 [1,4,10,3,0,9,6,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step133865 : Forces 13 101 11 [1,4,0,3,10,9,6,8,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133866 : Forces 13 101 11 [1,4,0,3,0,9,6,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step209807 : Forces 13 101 12 [1,4,0,3,0,9,6,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209808 : Forces 13 101 12 [1,4,11,3,0,9,6,8,0,7,10,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209809 : Forces 13 101 12 [1,4,0,3,11,9,6,8,0,7,10,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step209810 : Forces 13 101 12 [1,4,0,3,0,9,6,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step133867 : Forces 13 101 11 [1,4,0,3,0,9,6,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step209807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209808⟩, True.intro⟩, step209809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74198 : Forces 13 101 10 [1,4,0,3,0,9,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step133863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133864⟩, True.intro⟩, step133865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133866⟩, True.intro⟩, step133867⟩, True.intro⟩
  decide +kernel

theorem step74199 : Forces 13 101 10 [1,4,0,3,0,0,6,8,9,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step133868 : Forces 13 101 11 [1,4,0,3,0,0,6,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step133869 : Forces 13 101 11 [1,4,10,3,0,0,6,8,0,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step302044 : Forces 13 101 13 [1,4,0,3,10,0,6,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302045 : Forces 13 101 13 [1,4,12,3,10,0,6,8,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step302046 : Forces 13 101 13 [1,4,0,3,10,12,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step302047 : Forces 13 101 13 [1,4,0,3,10,0,6,8,12,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step209811 : Forces 13 101 12 [1,4,0,3,10,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step302044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302045⟩, True.intro⟩, True.intro⟩, step302046⟩, True.intro⟩, True.intro⟩, step302047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133870 : Forces 13 101 11 [1,4,0,3,10,0,6,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step209811
  decide +kernel

theorem step133871 : Forces 13 101 11 [1,4,0,3,0,10,6,8,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step133872 : Forces 13 101 11 [1,4,0,3,0,0,6,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step74200 : Forces 13 101 10 [1,4,0,3,0,0,6,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step133868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133869⟩, True.intro⟩, step133870⟩, step133871⟩, True.intro⟩, True.intro⟩, step133872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34757 : Forces 13 101 9 [1,4,0,3,0,0,6,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step74195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74196⟩, True.intro⟩, step74197⟩, step74198⟩, True.intro⟩, True.intro⟩, step74199⟩, True.intro⟩, step74200⟩, True.intro⟩
  decide +kernel

theorem step34758 : Forces 13 101 9 [1,4,0,3,0,0,6,0,8,7,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74201 : Forces 13 101 10 [1,4,0,3,0,0,6,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74202 : Forces 13 101 10 [1,4,9,3,0,0,6,0,0,7,8,2] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step209812 : Forces 13 101 12 [1,4,0,3,9,0,6,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step209813 : Forces 13 101 12 [1,4,11,3,9,0,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step209814 : Forces 13 101 12 [1,4,0,3,9,11,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step209815 : Forces 13 101 12 [1,4,0,3,9,0,6,11,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step376465 : Forces 13 101 14 [1,4,0,3,9,0,6,0,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376466 : Forces 13 101 14 [1,4,13,3,9,0,6,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376467 : Forces 13 101 14 [1,4,0,3,9,13,6,0,11,7,8,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step417925 : Forces 13 101 15 [1,4,0,3,9,0,6,13,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417926 : Forces 13 101 15 [1,4,14,3,9,0,6,13,11,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417927 : Forces 13 101 15 [1,4,0,3,9,14,6,13,11,7,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step376468 : Forces 13 101 14 [1,4,0,3,9,0,6,13,11,7,8,2] [] Required := by
  refine splitGap ?_ step417925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417926⟩, True.intro⟩, True.intro⟩, step417927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302048 : Forces 13 101 13 [1,4,0,3,9,0,6,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step376465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376466⟩, True.intro⟩, True.intro⟩, step376467⟩, True.intro⟩, step376468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209816 : Forces 13 101 12 [1,4,0,3,9,0,6,0,11,7,8,2] [] Required := by
  refine advance 3 5 ?_ step302048
  decide +kernel

theorem step133873 : Forces 13 101 11 [1,4,0,3,9,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step209812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209813⟩, True.intro⟩, True.intro⟩, step209814⟩, True.intro⟩, step209815⟩, step209816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74203 : Forces 13 101 10 [1,4,0,3,9,0,6,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step133873
  decide +kernel

theorem step74204 : Forces 13 101 10 [1,4,0,3,0,9,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step74205 : Forces 13 101 10 [1,4,0,3,0,0,6,9,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step209817 : Forces 13 101 12 [1,4,0,3,0,0,6,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step209818 : Forces 13 101 12 [1,4,11,3,0,0,6,0,9,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302049 : Forces 13 101 13 [1,4,0,3,11,0,6,0,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302050 : Forces 13 101 13 [1,4,12,3,11,0,6,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302051 : Forces 13 101 13 [1,4,0,3,11,12,6,0,9,7,8,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step302052 : Forces 13 101 13 [1,4,0,3,11,0,6,12,9,7,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step209819 : Forces 13 101 12 [1,4,0,3,11,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step302049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302050⟩, True.intro⟩, True.intro⟩, step302051⟩, True.intro⟩, step302052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209820 : Forces 13 101 12 [1,4,0,3,0,11,6,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step209821 : Forces 13 101 12 [1,4,0,3,0,0,6,11,9,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133874 : Forces 13 101 11 [1,4,0,3,0,0,6,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step209817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209818⟩, True.intro⟩, step209819⟩, step209820⟩, True.intro⟩, step209821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74206 : Forces 13 101 10 [1,4,0,3,0,0,6,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step133874
  decide +kernel

theorem step34759 : Forces 13 101 9 [1,4,0,3,0,0,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step74201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74202⟩, True.intro⟩, step74203⟩, step74204⟩, True.intro⟩, step74205⟩, step74206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15482 : Forces 13 101 8 [1,4,0,3,0,0,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step34753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34754⟩, True.intro⟩, step34755⟩, step34756⟩, True.intro⟩, step34757⟩, step34758⟩, True.intro⟩, step34759⟩, True.intro⟩
  decide +kernel

end Pure13L101
