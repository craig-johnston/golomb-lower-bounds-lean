import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32693 : Forces 13 101 9 [1,3,0,0,0,7,5,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step32694 : Forces 13 101 9 [1,3,8,0,0,7,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step70009 : Forces 13 101 10 [1,3,0,8,0,7,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step70010 : Forces 13 101 10 [1,3,9,8,0,7,5,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step127310 : Forces 13 101 11 [1,3,0,8,9,7,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step127311 : Forces 13 101 11 [1,3,10,8,9,7,5,0,6,0,0,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step127312 : Forces 13 101 11 [1,3,0,8,9,7,5,10,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step127313 : Forces 13 101 11 [1,3,0,8,9,7,5,0,6,10,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127314 : Forces 13 101 11 [1,3,0,8,9,7,5,0,6,0,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70011 : Forces 13 101 10 [1,3,0,8,9,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127312⟩, True.intro⟩, step127313⟩, step127314⟩, True.intro⟩
  decide +kernel

theorem step70012 : Forces 13 101 10 [1,3,0,8,0,7,5,9,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step70013 : Forces 13 101 10 [1,3,0,8,0,7,5,0,6,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step127315 : Forces 13 101 11 [1,3,0,8,0,7,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step436743 : Forces 13 101 16 [1,3,10,8,0,7,5,0,6,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step436744 : Forces 13 101 16 [1,3,10,8,15,7,5,0,6,0,9,2] [] Required := by
  refine collision 0 4 4 6 22 ?_
  decide +kernel

theorem step436745 : Forces 13 101 16 [1,3,10,8,0,7,5,15,6,0,9,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step436746 : Forces 13 101 16 [1,3,10,8,0,7,5,0,6,15,9,2] [] Required := by
  refine collision 1 4 8 10 21 ?_
  decide +kernel

theorem step415025 : Forces 13 101 15 [1,3,10,8,0,7,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step436743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436744⟩, True.intro⟩, True.intro⟩, step436745⟩, True.intro⟩, step436746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370811 : Forces 13 101 14 [1,3,10,8,0,7,5,0,6,0,9,2] [] Required := by
  refine advance 0 3 ?_ step415025
  decide +kernel

theorem step292001 : Forces 13 101 13 [1,3,10,8,0,7,5,0,6,0,9,2] [] Required := by
  refine advance 1 3 ?_ step370811
  decide +kernel

theorem step201427 : Forces 13 101 12 [1,3,10,8,0,7,5,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step292001
  decide +kernel

theorem step127316 : Forces 13 101 11 [1,3,10,8,0,7,5,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201427
  decide +kernel

theorem step370812 : Forces 13 101 14 [1,3,0,8,10,7,5,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370813 : Forces 13 101 14 [1,3,13,8,10,7,5,0,6,0,9,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step370814 : Forces 13 101 14 [1,3,0,8,10,7,5,13,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step370815 : Forces 13 101 14 [1,3,0,8,10,7,5,0,6,13,9,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step292002 : Forces 13 101 13 [1,3,0,8,10,7,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step370812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370814⟩, True.intro⟩, step370815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201428 : Forces 13 101 12 [1,3,0,8,10,7,5,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step292002
  decide +kernel

theorem step127317 : Forces 13 101 11 [1,3,0,8,10,7,5,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201428
  decide +kernel

theorem step370816 : Forces 13 101 14 [1,3,0,8,0,7,5,10,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370817 : Forces 13 101 14 [1,3,13,8,0,7,5,10,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step370818 : Forces 13 101 14 [1,3,0,8,13,7,5,10,6,0,9,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step370819 : Forces 13 101 14 [1,3,0,8,0,7,5,10,6,13,9,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step292003 : Forces 13 101 13 [1,3,0,8,0,7,5,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step370816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370817⟩, True.intro⟩, step370818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201429 : Forces 13 101 12 [1,3,0,8,0,7,5,10,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step292003
  decide +kernel

theorem step127318 : Forces 13 101 11 [1,3,0,8,0,7,5,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201429
  decide +kernel

theorem step370820 : Forces 13 101 14 [1,3,0,8,0,7,5,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370821 : Forces 13 101 14 [1,3,13,8,0,7,5,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step370822 : Forces 13 101 14 [1,3,0,8,13,7,5,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step370823 : Forces 13 101 14 [1,3,0,8,0,7,5,13,6,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292004 : Forces 13 101 13 [1,3,0,8,0,7,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step370820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370821⟩, True.intro⟩, step370822⟩, True.intro⟩, True.intro⟩, step370823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201430 : Forces 13 101 12 [1,3,0,8,0,7,5,0,6,10,9,2] [] Required := by
  refine advance 5 7 ?_ step292004
  decide +kernel

theorem step127319 : Forces 13 101 11 [1,3,0,8,0,7,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201430
  decide +kernel

theorem step70014 : Forces 13 101 10 [1,3,0,8,0,7,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step127315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127316⟩, True.intro⟩, step127317⟩, True.intro⟩, True.intro⟩, step127318⟩, True.intro⟩, step127319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32695 : Forces 13 101 9 [1,3,0,8,0,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step70009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70010⟩, True.intro⟩, step70011⟩, True.intro⟩, True.intro⟩, step70012⟩, True.intro⟩, step70013⟩, step70014⟩, True.intro⟩
  decide +kernel

theorem step70015 : Forces 13 101 10 [1,3,0,0,8,7,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step70016 : Forces 13 101 10 [1,3,9,0,8,7,5,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step127320 : Forces 13 101 11 [1,3,0,9,8,7,5,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step127321 : Forces 13 101 11 [1,3,10,9,8,7,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step127322 : Forces 13 101 11 [1,3,0,9,8,7,5,10,6,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step201431 : Forces 13 101 12 [1,3,0,9,8,7,5,0,6,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201432 : Forces 13 101 12 [1,3,11,9,8,7,5,0,6,10,0,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step201433 : Forces 13 101 12 [1,3,0,9,8,7,5,11,6,10,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step201434 : Forces 13 101 12 [1,3,0,9,8,7,5,0,6,10,11,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step127323 : Forces 13 101 11 [1,3,0,9,8,7,5,0,6,10,0,2] [] Required := by
  refine splitGap ?_ step201431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201433⟩, True.intro⟩, True.intro⟩, step201434⟩, True.intro⟩
  decide +kernel

theorem step127324 : Forces 13 101 11 [1,3,0,9,8,7,5,0,6,0,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70017 : Forces 13 101 10 [1,3,0,9,8,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step127320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127322⟩, True.intro⟩, step127323⟩, step127324⟩, True.intro⟩
  decide +kernel

theorem step70018 : Forces 13 101 10 [1,3,0,0,8,7,5,9,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step70019 : Forces 13 101 10 [1,3,0,0,8,7,5,0,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step127325 : Forces 13 101 11 [1,3,0,0,8,7,5,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step127326 : Forces 13 101 11 [1,3,10,0,8,7,5,0,6,0,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step370824 : Forces 13 101 14 [1,3,0,10,8,7,5,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370825 : Forces 13 101 14 [1,3,13,10,8,7,5,0,6,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step370826 : Forces 13 101 14 [1,3,0,10,8,7,5,13,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step370827 : Forces 13 101 14 [1,3,0,10,8,7,5,0,6,13,9,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step292005 : Forces 13 101 13 [1,3,0,10,8,7,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step370824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370826⟩, True.intro⟩, step370827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201435 : Forces 13 101 12 [1,3,0,10,8,7,5,0,6,0,9,2] [] Required := by
  refine advance 5 7 ?_ step292005
  decide +kernel

theorem step127327 : Forces 13 101 11 [1,3,0,10,8,7,5,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201435
  decide +kernel

theorem step127328 : Forces 13 101 11 [1,3,0,0,8,7,5,10,6,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step370828 : Forces 13 101 14 [1,3,0,0,8,7,5,0,6,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step370829 : Forces 13 101 14 [1,3,13,0,8,7,5,0,6,10,9,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step370830 : Forces 13 101 14 [1,3,0,13,8,7,5,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step370831 : Forces 13 101 14 [1,3,0,0,8,7,5,13,6,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292006 : Forces 13 101 13 [1,3,0,0,8,7,5,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step370828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370829⟩, step370830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201436 : Forces 13 101 12 [1,3,0,0,8,7,5,0,6,10,9,2] [] Required := by
  refine advance 5 7 ?_ step292006
  decide +kernel

theorem step127329 : Forces 13 101 11 [1,3,0,0,8,7,5,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step201436
  decide +kernel

theorem step70020 : Forces 13 101 10 [1,3,0,0,8,7,5,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step127325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127326⟩, step127327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127328⟩, True.intro⟩, step127329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32696 : Forces 13 101 9 [1,3,0,0,8,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step70015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70016⟩, step70017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70018⟩, True.intro⟩, step70019⟩, step70020⟩, True.intro⟩
  decide +kernel

theorem step32697 : Forces 13 101 9 [1,3,0,0,0,7,5,8,6,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step70021 : Forces 13 101 10 [1,3,0,0,0,7,5,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step70022 : Forces 13 101 10 [1,3,9,0,0,7,5,0,6,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step70023 : Forces 13 101 10 [1,3,0,9,0,7,5,0,6,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step127330 : Forces 13 101 11 [1,3,0,0,9,7,5,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step127331 : Forces 13 101 11 [1,3,10,0,9,7,5,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step201437 : Forces 13 101 12 [1,3,0,10,9,7,5,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201438 : Forces 13 101 12 [1,3,11,10,9,7,5,0,6,8,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step201439 : Forces 13 101 12 [1,3,0,10,9,7,5,11,6,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step201440 : Forces 13 101 12 [1,3,0,10,9,7,5,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step127332 : Forces 13 101 11 [1,3,0,10,9,7,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step201437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201439⟩, True.intro⟩, True.intro⟩, step201440⟩, True.intro⟩
  decide +kernel

theorem step127333 : Forces 13 101 11 [1,3,0,0,9,7,5,10,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step127334 : Forces 13 101 11 [1,3,0,0,9,7,5,0,6,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step70024 : Forces 13 101 10 [1,3,0,0,9,7,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step127330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127331⟩, step127332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127333⟩, True.intro⟩, True.intro⟩, step127334⟩, True.intro⟩
  decide +kernel

theorem step70025 : Forces 13 101 10 [1,3,0,0,0,7,5,9,6,8,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step127335 : Forces 13 101 11 [1,3,0,0,0,7,5,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step127336 : Forces 13 101 11 [1,3,10,0,0,7,5,0,6,8,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step370832 : Forces 13 101 14 [1,3,0,10,0,7,5,0,6,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370833 : Forces 13 101 14 [1,3,13,10,0,7,5,0,6,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370834 : Forces 13 101 14 [1,3,0,10,13,7,5,0,6,8,9,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step370835 : Forces 13 101 14 [1,3,0,10,0,7,5,13,6,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step292007 : Forces 13 101 13 [1,3,0,10,0,7,5,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step370832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370833⟩, True.intro⟩, step370834⟩, True.intro⟩, True.intro⟩, step370835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201441 : Forces 13 101 12 [1,3,0,10,0,7,5,0,6,8,9,2] [] Required := by
  refine advance 5 7 ?_ step292007
  decide +kernel

theorem step127337 : Forces 13 101 11 [1,3,0,10,0,7,5,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step201441
  decide +kernel

theorem step127338 : Forces 13 101 11 [1,3,0,0,10,7,5,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127339 : Forces 13 101 11 [1,3,0,0,0,7,5,10,6,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step70026 : Forces 13 101 10 [1,3,0,0,0,7,5,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step127335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127336⟩, step127337⟩, step127338⟩, True.intro⟩, True.intro⟩, step127339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32698 : Forces 13 101 9 [1,3,0,0,0,7,5,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step70021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70022⟩, step70023⟩, step70024⟩, True.intro⟩, True.intro⟩, step70025⟩, True.intro⟩, True.intro⟩, step70026⟩, True.intro⟩
  decide +kernel

theorem step70027 : Forces 13 101 10 [1,3,0,0,0,7,5,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step70028 : Forces 13 101 10 [1,3,9,0,0,7,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step201442 : Forces 13 101 12 [1,3,0,9,0,7,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step370836 : Forces 13 101 14 [1,3,11,9,0,7,5,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step370837 : Forces 13 101 14 [1,3,11,9,13,7,5,0,6,0,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step370838 : Forces 13 101 14 [1,3,11,9,0,7,5,13,6,0,8,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step370839 : Forces 13 101 14 [1,3,11,9,0,7,5,0,6,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step292008 : Forces 13 101 13 [1,3,11,9,0,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step370836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370837⟩, True.intro⟩, True.intro⟩, step370838⟩, True.intro⟩, step370839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201443 : Forces 13 101 12 [1,3,11,9,0,7,5,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step292008
  decide +kernel

theorem step370840 : Forces 13 101 14 [1,3,0,9,11,7,5,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370841 : Forces 13 101 14 [1,3,13,9,11,7,5,0,6,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step370842 : Forces 13 101 14 [1,3,0,9,11,7,5,13,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step370843 : Forces 13 101 14 [1,3,0,9,11,7,5,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step292009 : Forces 13 101 13 [1,3,0,9,11,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step370840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370842⟩, True.intro⟩, step370843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201444 : Forces 13 101 12 [1,3,0,9,11,7,5,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step292009
  decide +kernel

theorem step370844 : Forces 13 101 14 [1,3,0,9,0,7,5,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370845 : Forces 13 101 14 [1,3,13,9,0,7,5,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step370846 : Forces 13 101 14 [1,3,0,9,13,7,5,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step370847 : Forces 13 101 14 [1,3,0,9,0,7,5,11,6,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step292010 : Forces 13 101 13 [1,3,0,9,0,7,5,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step370844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370845⟩, True.intro⟩, step370846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201445 : Forces 13 101 12 [1,3,0,9,0,7,5,11,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step292010
  decide +kernel

theorem step370848 : Forces 13 101 14 [1,3,0,9,0,7,5,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370849 : Forces 13 101 14 [1,3,13,9,0,7,5,0,6,11,8,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step370850 : Forces 13 101 14 [1,3,0,9,13,7,5,0,6,11,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step370851 : Forces 13 101 14 [1,3,0,9,0,7,5,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step292011 : Forces 13 101 13 [1,3,0,9,0,7,5,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step370848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370849⟩, True.intro⟩, step370850⟩, True.intro⟩, True.intro⟩, step370851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201446 : Forces 13 101 12 [1,3,0,9,0,7,5,0,6,11,8,2] [] Required := by
  refine advance 5 7 ?_ step292011
  decide +kernel

theorem step127340 : Forces 13 101 11 [1,3,0,9,0,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201443⟩, True.intro⟩, step201444⟩, True.intro⟩, True.intro⟩, step201445⟩, True.intro⟩, step201446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70029 : Forces 13 101 10 [1,3,0,9,0,7,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127340
  decide +kernel

theorem step201447 : Forces 13 101 12 [1,3,0,0,9,7,5,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step370852 : Forces 13 101 14 [1,3,11,0,9,7,5,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step449652 : Forces 13 101 18 [1,3,11,13,9,7,5,0,6,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449653 : Forces 13 101 18 [1,3,11,13,9,7,5,17,6,0,8,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step449654 : Forces 13 101 18 [1,3,11,13,9,7,5,0,6,17,8,2] [] Required := by
  refine collision 1 4 9 12 27 ?_
  decide +kernel

theorem step446027 : Forces 13 101 17 [1,3,11,13,9,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step449652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449653⟩, True.intro⟩, step449654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436747 : Forces 13 101 16 [1,3,11,13,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 4 6 ?_ step446027
  decide +kernel

theorem step415026 : Forces 13 101 15 [1,3,11,13,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step436747
  decide +kernel

theorem step370853 : Forces 13 101 14 [1,3,11,13,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step415026
  decide +kernel

theorem step370854 : Forces 13 101 14 [1,3,11,0,9,7,5,13,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step370855 : Forces 13 101 14 [1,3,11,0,9,7,5,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step292012 : Forces 13 101 13 [1,3,11,0,9,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step370852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370854⟩, True.intro⟩, step370855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201448 : Forces 13 101 12 [1,3,11,0,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step292012
  decide +kernel

theorem step370856 : Forces 13 101 14 [1,3,0,11,9,7,5,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step370857 : Forces 13 101 14 [1,3,13,11,9,7,5,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step415027 : Forces 13 101 15 [1,3,0,11,9,7,5,13,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415028 : Forces 13 101 15 [1,3,14,11,9,7,5,13,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415029 : Forces 13 101 15 [1,3,0,11,9,7,5,13,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step370858 : Forces 13 101 14 [1,3,0,11,9,7,5,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step415027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370859 : Forces 13 101 14 [1,3,0,11,9,7,5,0,6,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step292013 : Forces 13 101 13 [1,3,0,11,9,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step370856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370858⟩, True.intro⟩, step370859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201449 : Forces 13 101 12 [1,3,0,11,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step292013
  decide +kernel

theorem step201450 : Forces 13 101 12 [1,3,0,0,9,7,5,11,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step201451 : Forces 13 101 12 [1,3,0,0,9,7,5,0,6,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step127341 : Forces 13 101 11 [1,3,0,0,9,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step201447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201448⟩, step201449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201450⟩, True.intro⟩, step201451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70030 : Forces 13 101 10 [1,3,0,0,9,7,5,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127341
  decide +kernel

theorem step201452 : Forces 13 101 12 [1,3,0,0,0,7,5,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step201453 : Forces 13 101 12 [1,3,11,0,0,7,5,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step370860 : Forces 13 101 14 [1,3,0,11,0,7,5,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step370861 : Forces 13 101 14 [1,3,13,11,0,7,5,9,6,0,8,2] [] Required := by
  refine collision 1 4 5 9 27 ?_
  decide +kernel

theorem step370862 : Forces 13 101 14 [1,3,0,11,13,7,5,9,6,0,8,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step370863 : Forces 13 101 14 [1,3,0,11,0,7,5,9,6,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step292014 : Forces 13 101 13 [1,3,0,11,0,7,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step370860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370861⟩, True.intro⟩, step370862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201454 : Forces 13 101 12 [1,3,0,11,0,7,5,9,6,0,8,2] [] Required := by
  refine advance 5 7 ?_ step292014
  decide +kernel

theorem step201455 : Forces 13 101 12 [1,3,0,0,11,7,5,9,6,0,8,2] [] Required := by
  refine priced 5002 [(145,p 0xc98a48c520628e314614a2933c718838c2),(290,p 0x326292294814a38f24418820c2),(362,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step201456 : Forces 13 101 12 [1,3,0,0,0,7,5,9,6,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step127342 : Forces 13 101 11 [1,3,0,0,0,7,5,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step201452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201453⟩, step201454⟩, step201455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70031 : Forces 13 101 10 [1,3,0,0,0,7,5,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127342
  decide +kernel

theorem step201457 : Forces 13 101 12 [1,3,0,0,0,7,5,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step201458 : Forces 13 101 12 [1,3,11,0,0,7,5,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step370864 : Forces 13 101 14 [1,3,0,11,0,7,5,0,6,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step370865 : Forces 13 101 14 [1,3,13,11,0,7,5,0,6,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370866 : Forces 13 101 14 [1,3,0,11,13,7,5,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step370867 : Forces 13 101 14 [1,3,0,11,0,7,5,13,6,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step292015 : Forces 13 101 13 [1,3,0,11,0,7,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step370864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370865⟩, True.intro⟩, step370866⟩, True.intro⟩, True.intro⟩, step370867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201459 : Forces 13 101 12 [1,3,0,11,0,7,5,0,6,9,8,2] [] Required := by
  refine advance 5 7 ?_ step292015
  decide +kernel

theorem step201460 : Forces 13 101 12 [1,3,0,0,11,7,5,0,6,9,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step201461 : Forces 13 101 12 [1,3,0,0,0,7,5,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step127343 : Forces 13 101 11 [1,3,0,0,0,7,5,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step201457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201458⟩, step201459⟩, step201460⟩, True.intro⟩, True.intro⟩, step201461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70032 : Forces 13 101 10 [1,3,0,0,0,7,5,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step127343
  decide +kernel

theorem step32699 : Forces 13 101 9 [1,3,0,0,0,7,5,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step70027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70028⟩, step70029⟩, step70030⟩, True.intro⟩, True.intro⟩, step70031⟩, True.intro⟩, step70032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14551 : Forces 13 101 8 [1,3,0,0,0,7,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32694⟩, step32695⟩, step32696⟩, True.intro⟩, True.intro⟩, step32697⟩, True.intro⟩, step32698⟩, step32699⟩, True.intro⟩
  decide +kernel

theorem step32700 : Forces 13 101 9 [1,3,0,0,0,0,5,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x659314918a41344f2c518828c2),(1,p 0x32c98a4913cd24418820c2),(1,p 0xc98a50f34b1c318818c2)] ?_
  decide +kernel

theorem step32701 : Forces 13 101 9 [1,3,8,0,0,0,5,7,6,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step70033 : Forces 13 101 10 [1,3,0,8,0,0,5,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70034 : Forces 13 101 10 [1,3,9,8,0,0,5,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step70035 : Forces 13 101 10 [1,3,0,8,9,0,5,7,6,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step70036 : Forces 13 101 10 [1,3,0,8,0,9,5,7,6,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x1964c524529029472239482c418820c2),(1,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step70037 : Forces 13 101 10 [1,3,0,8,0,0,5,7,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step127344 : Forces 13 101 11 [1,3,0,8,0,0,5,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step127345 : Forces 13 101 11 [1,3,10,8,0,0,5,7,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step127346 : Forces 13 101 11 [1,3,0,8,10,0,5,7,6,0,9,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step415030 : Forces 13 101 15 [1,3,0,8,0,10,5,7,6,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415031 : Forces 13 101 15 [1,3,14,8,0,10,5,7,6,0,9,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step415032 : Forces 13 101 15 [1,3,0,8,14,10,5,7,6,0,9,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step415033 : Forces 13 101 15 [1,3,0,8,0,10,5,7,6,14,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370868 : Forces 13 101 14 [1,3,0,8,0,10,5,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step415030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415031⟩, True.intro⟩, step415032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292016 : Forces 13 101 13 [1,3,0,8,0,10,5,7,6,0,9,2] [] Required := by
  refine advance 7 9 ?_ step370868
  decide +kernel

theorem step201462 : Forces 13 101 12 [1,3,0,8,0,10,5,7,6,0,9,2] [] Required := by
  refine advance 6 8 ?_ step292016
  decide +kernel

theorem step127347 : Forces 13 101 11 [1,3,0,8,0,10,5,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step201462
  decide +kernel

theorem step127348 : Forces 13 101 11 [1,3,0,8,0,0,5,7,6,10,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step70038 : Forces 13 101 10 [1,3,0,8,0,0,5,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step127344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127345⟩, True.intro⟩, step127346⟩, step127347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32702 : Forces 13 101 9 [1,3,0,8,0,0,5,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step70033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70034⟩, True.intro⟩, step70035⟩, step70036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70037⟩, step70038⟩, True.intro⟩
  decide +kernel

theorem step32703 : Forces 13 101 9 [1,3,0,0,8,0,5,7,6,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step32704 : Forces 13 101 9 [1,3,0,0,0,8,5,7,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step32705 : Forces 13 101 9 [1,3,0,0,0,0,5,7,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step70039 : Forces 13 101 10 [1,3,0,0,0,0,5,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step70040 : Forces 13 101 10 [1,3,9,0,0,0,5,7,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step201463 : Forces 13 101 12 [1,3,0,9,0,0,5,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step201464 : Forces 13 101 12 [1,3,11,9,0,0,5,7,6,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a4113452902946),(4,p 0x1a294a)] ?_
  decide +kernel

theorem step415034 : Forces 13 101 15 [1,3,0,9,11,0,5,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415035 : Forces 13 101 15 [1,3,14,9,11,0,5,7,6,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step436748 : Forces 13 101 16 [1,3,0,9,11,14,5,7,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436749 : Forces 13 101 16 [1,3,15,9,11,14,5,7,6,0,8,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step436750 : Forces 13 101 16 [1,3,0,9,11,14,5,7,6,15,8,2] [] Required := by
  refine collision 4 6 9 12 25 ?_
  decide +kernel

theorem step415036 : Forces 13 101 15 [1,3,0,9,11,14,5,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step436748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415037 : Forces 13 101 15 [1,3,0,9,11,0,5,7,6,14,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step370869 : Forces 13 101 14 [1,3,0,9,11,0,5,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step415034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415035⟩, True.intro⟩, True.intro⟩, step415036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292017 : Forces 13 101 13 [1,3,0,9,11,0,5,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step370869
  decide +kernel

theorem step201465 : Forces 13 101 12 [1,3,0,9,11,0,5,7,6,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292017
  decide +kernel

theorem step415038 : Forces 13 101 15 [1,3,0,9,0,11,5,7,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415039 : Forces 13 101 15 [1,3,14,9,0,11,5,7,6,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step415040 : Forces 13 101 15 [1,3,0,9,14,11,5,7,6,0,8,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step415041 : Forces 13 101 15 [1,3,0,9,0,11,5,7,6,14,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370870 : Forces 13 101 14 [1,3,0,9,0,11,5,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step415038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415039⟩, True.intro⟩, step415040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292018 : Forces 13 101 13 [1,3,0,9,0,11,5,7,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step370870
  decide +kernel

theorem step201466 : Forces 13 101 12 [1,3,0,9,0,11,5,7,6,0,8,2] [] Required := by
  refine advance 6 8 ?_ step292018
  decide +kernel

theorem step201467 : Forces 13 101 12 [1,3,0,9,0,0,5,7,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127349 : Forces 13 101 11 [1,3,0,9,0,0,5,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step201463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201464⟩, True.intro⟩, step201465⟩, step201466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70041 : Forces 13 101 10 [1,3,0,9,0,0,5,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127349
  decide +kernel

theorem step201468 : Forces 13 101 12 [1,3,0,0,9,0,5,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201469 : Forces 13 101 12 [1,3,11,0,9,0,5,7,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step201470 : Forces 13 101 12 [1,3,0,11,9,0,5,7,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931439882c518828c2),(1,p 0x631818c6),(1,p 0x18c6)] ?_
  decide +kernel

theorem step201471 : Forces 13 101 12 [1,3,0,0,9,11,5,7,6,0,8,2] [] Required := by
  refine priced 9999 [(215,p 0x64c5246290314714a3112c518828c2),(430,p 0x326292314814a3912c518828c2),(215,p 0x326292314814a38f2c518828c2),(753,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step201472 : Forces 13 101 12 [1,3,0,0,9,0,5,7,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127350 : Forces 13 101 11 [1,3,0,0,9,0,5,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step201468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201469⟩, step201470⟩, True.intro⟩, step201471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70042 : Forces 13 101 10 [1,3,0,0,9,0,5,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step127350
  decide +kernel

theorem step70043 : Forces 13 101 10 [1,3,0,0,0,9,5,7,6,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step70044 : Forces 13 101 10 [1,3,0,0,0,0,5,7,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step32706 : Forces 13 101 9 [1,3,0,0,0,0,5,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step70039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70040⟩, step70041⟩, step70042⟩, step70043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14552 : Forces 13 101 8 [1,3,0,0,0,0,5,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step32700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32701⟩, step32702⟩, step32703⟩, step32704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32705⟩, step32706⟩, True.intro⟩
  decide +kernel

end Pure13L101
