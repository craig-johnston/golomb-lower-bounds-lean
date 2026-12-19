import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19880 : Forces 13 101 8 [2,1,0,0,0,0,5,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19881 : Forces 13 101 8 [2,1,7,0,0,0,5,0,6,0,0,4] [] Required := by
  refine priced 9999 [(588,p 0xcb2629254a41c9a278a41852082902),(588,p 0xcb25a924c941c79e58841842082102),(589,p 0xcae52924c841c7962108),(588,p 0xc94a5084207962108),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step19882 : Forces 13 101 8 [2,1,0,7,0,0,5,0,6,0,0,4] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step44801 : Forces 13 101 9 [2,1,0,0,7,0,5,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44802 : Forces 13 101 9 [2,1,8,0,7,0,5,0,6,0,0,4] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c831468a41852082902),(277,p 0x65931492a4a0e4c831468a41852082902),(278,p 0x65931492a4a0e44731468a41852082902),(1111,p 0xc94a508420318c),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step44803 : Forces 13 101 9 [2,1,0,8,7,0,5,0,6,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(577,p 0x6593149324a0e4c831439882c518828c2),(321,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step92315 : Forces 13 101 10 [2,1,0,0,7,8,5,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step92316 : Forces 13 101 10 [2,1,9,0,7,8,5,0,6,0,0,4] [] Required := by
  refine priced 10003 [(488,p 0x32c98a497290712830941478e41872083902),(1219,p 0xcae52924c841c2108),(976,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step92317 : Forces 13 101 10 [2,1,0,9,7,8,5,0,6,0,0,4] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step92318 : Forces 13 101 10 [2,1,0,0,7,8,5,9,6,0,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step92319 : Forces 13 101 10 [2,1,0,0,7,8,5,0,6,9,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step92320 : Forces 13 101 10 [2,1,0,0,7,8,5,0,6,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44804 : Forces 13 101 9 [2,1,0,0,7,8,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step92315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92316⟩, step92317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92318⟩, True.intro⟩, step92319⟩, step92320⟩, True.intro⟩
  decide +kernel

theorem step44805 : Forces 13 101 9 [2,1,0,0,7,0,5,8,6,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step44806 : Forces 13 101 9 [2,1,0,0,7,0,5,0,6,8,0,4] [] Required := by
  refine priced 10003 [(575,p 0x64c5a862d25ca41c990628f2c518828c2),(230,p 0x64c5a862d254a41c88e628f2c518828c2),(115,p 0x64c5a862d254941c78e628b24418820c2),(689,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step92321 : Forces 13 101 10 [2,1,0,0,7,0,5,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92322 : Forces 13 101 10 [2,1,9,0,7,0,5,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92323 : Forces 13 101 10 [2,1,0,9,7,0,5,0,6,0,8,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155574 : Forces 13 101 11 [2,1,0,0,7,9,5,0,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155575 : Forces 13 101 11 [2,1,10,0,7,9,5,0,6,0,8,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step155576 : Forces 13 101 11 [2,1,0,10,7,9,5,0,6,0,8,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step155577 : Forces 13 101 11 [2,1,0,0,7,9,5,10,6,0,8,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step155578 : Forces 13 101 11 [2,1,0,0,7,9,5,0,6,10,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step92324 : Forces 13 101 10 [2,1,0,0,7,9,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step155574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155575⟩, step155576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155577⟩, True.intro⟩, step155578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92325 : Forces 13 101 10 [2,1,0,0,7,0,5,9,6,0,8,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40a51c992628f34618828c2),(3,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step155579 : Forces 13 101 11 [2,1,0,0,7,0,5,0,6,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155580 : Forces 13 101 11 [2,1,10,0,7,0,5,0,6,9,8,4] [] Required := by
  refine priced 10001 [(455,p 0x2a520e44731468a41852082902),(454,p 0x26420e3c731458841842082102),(1818,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step155581 : Forces 13 101 11 [2,1,0,10,7,0,5,0,6,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155582 : Forces 13 101 11 [2,1,0,0,7,10,5,0,6,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step155583 : Forces 13 101 11 [2,1,0,0,7,0,5,10,6,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step92326 : Forces 13 101 10 [2,1,0,0,7,0,5,0,6,9,8,4] [] Required := by
  refine splitGap ?_ step155579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155580⟩, step155581⟩, True.intro⟩, step155582⟩, True.intro⟩, step155583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44807 : Forces 13 101 9 [2,1,0,0,7,0,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step92321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92322⟩, step92323⟩, True.intro⟩, step92324⟩, True.intro⟩, step92325⟩, True.intro⟩, step92326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19883 : Forces 13 101 8 [2,1,0,0,7,0,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step44801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44802⟩, step44803⟩, True.intro⟩, step44804⟩, True.intro⟩, step44805⟩, True.intro⟩, step44806⟩, step44807⟩, True.intro⟩
  decide +kernel

theorem step44808 : Forces 13 101 9 [2,1,0,0,0,7,5,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step44809 : Forces 13 101 9 [2,1,8,0,0,7,5,0,6,0,0,4] [] Required := by
  refine priced 10000 [(172,p 0x659314932520e29062678e41872083102),(1380,p 0x6592d49264a0e21061e58841842082102),(345,p 0xcaa529221081a2108),(172,p 0x32529421081a2108),(345,p 0xc94a508420314a)] ?_
  decide +kernel

theorem step44810 : Forces 13 101 9 [2,1,0,8,0,7,5,0,6,0,0,4] [] Required := by
  refine priced 9996 [(222,p 0x659314932620e2d062649483c718838c2),(222,p 0x65931492a4a0e25061e394824418820c2),(667,p 0x6593149264a0e21061e314824418820c2),(222,p 0x6592d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step92327 : Forces 13 101 10 [2,1,0,0,8,7,5,0,6,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step92328 : Forces 13 101 10 [2,1,9,0,8,7,5,0,6,0,0,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step92329 : Forces 13 101 10 [2,1,0,9,8,7,5,0,6,0,0,4] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step92330 : Forces 13 101 10 [2,1,0,0,8,7,5,9,6,0,0,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step92331 : Forces 13 101 10 [2,1,0,0,8,7,5,0,6,9,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step155584 : Forces 13 101 11 [2,1,0,0,8,7,5,0,6,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155585 : Forces 13 101 11 [2,1,10,0,8,7,5,0,6,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155586 : Forces 13 101 11 [2,1,0,10,8,7,5,0,6,0,9,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step155587 : Forces 13 101 11 [2,1,0,0,8,7,5,10,6,0,9,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step237371 : Forces 13 101 12 [2,1,0,0,8,7,5,0,6,10,9,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step237372 : Forces 13 101 12 [2,1,11,0,8,7,5,0,6,10,9,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step237373 : Forces 13 101 12 [2,1,0,11,8,7,5,0,6,10,9,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step237374 : Forces 13 101 12 [2,1,0,0,8,7,5,11,6,10,9,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step155588 : Forces 13 101 11 [2,1,0,0,8,7,5,0,6,10,9,4] [] Required := by
  refine splitGap ?_ step237371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237372⟩, step237373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92332 : Forces 13 101 10 [2,1,0,0,8,7,5,0,6,0,9,4] [] Required := by
  refine splitGap ?_ step155584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155585⟩, step155586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155587⟩, True.intro⟩, step155588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44811 : Forces 13 101 9 [2,1,0,0,8,7,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step92327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92328⟩, step92329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92330⟩, True.intro⟩, step92331⟩, step92332⟩, True.intro⟩
  decide +kernel

theorem step44812 : Forces 13 101 9 [2,1,0,0,0,7,5,8,6,0,0,4] [] Required := by
  refine priced 10000 [(435,p 0x32c98a48c520528e4cf34618828c2),(217,p 0x1964c52452903cd2c518820c2),(218,p 0x1964c52452903cd24418820c2),(434,p 0xcb262923cb24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step44813 : Forces 13 101 9 [2,1,0,0,0,7,5,0,6,8,0,4] [] Required := by
  refine priced 9998 [(175,p 0x64c5a862d264c41c5a0c5513c718838c2),(264,p 0x64c5a862d254941c4a0c3cd24418820c2),(789,p 0x64c5a862d24c941c420c3cd24418820c2),(351,p 0x3262d42d6926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step44814 : Forces 13 101 9 [2,1,0,0,0,7,5,0,6,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step19884 : Forces 13 101 8 [2,1,0,0,0,7,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step44808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44809⟩, step44810⟩, step44811⟩, True.intro⟩, True.intro⟩, step44812⟩, True.intro⟩, step44813⟩, step44814⟩, True.intro⟩
  decide +kernel

theorem step19885 : Forces 13 101 8 [2,1,0,0,0,0,5,7,6,0,0,4] [] Required := by
  refine priced 10000 [(180,p 0xcb26292314816a3954cf2c518828c2),(541,p 0x659314918a41344f2c518828c2),(180,p 0x659314918a41344d2c518828c2),(180,p 0x6592d4914a4133cb24418820c2),(90,p 0xc94a5112c91c318818c2),(180,p 0xc94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step19886 : Forces 13 101 8 [2,1,0,0,0,0,5,0,6,7,0,4] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4a9283913cd24418820c2)] ?_
  decide +kernel

theorem step44815 : Forces 13 101 9 [2,1,0,0,0,0,5,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44816 : Forces 13 101 9 [2,1,8,0,0,0,5,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step92333 : Forces 13 101 10 [2,1,0,8,0,0,5,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92334 : Forces 13 101 10 [2,1,9,8,0,0,5,0,6,0,7,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step92335 : Forces 13 101 10 [2,1,0,8,9,0,5,0,6,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step92336 : Forces 13 101 10 [2,1,0,8,0,9,5,0,6,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step92337 : Forces 13 101 10 [2,1,0,8,0,0,5,9,6,0,7,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step92338 : Forces 13 101 10 [2,1,0,8,0,0,5,0,6,9,7,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44817 : Forces 13 101 9 [2,1,0,8,0,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step92333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92334⟩, True.intro⟩, step92335⟩, step92336⟩, True.intro⟩, step92337⟩, True.intro⟩, step92338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92339 : Forces 13 101 10 [2,1,0,0,8,0,5,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step395833 : Forces 13 101 14 [2,1,9,0,8,0,5,0,6,0,7,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step395834 : Forces 13 101 14 [2,1,9,13,8,0,5,0,6,0,7,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429013 : Forces 13 101 15 [2,1,9,0,8,13,5,0,6,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429014 : Forces 13 101 15 [2,1,9,14,8,13,5,0,6,0,7,4] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step443223 : Forces 13 101 16 [2,1,9,0,8,13,5,14,6,0,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443224 : Forces 13 101 16 [2,1,9,15,8,13,5,14,6,0,7,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443225 : Forces 13 101 16 [2,1,9,0,8,13,5,14,6,15,7,4] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step429015 : Forces 13 101 15 [2,1,9,0,8,13,5,14,6,0,7,4] [] Required := by
  refine splitGap ?_ step443223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429016 : Forces 13 101 15 [2,1,9,0,8,13,5,0,6,14,7,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step395835 : Forces 13 101 14 [2,1,9,0,8,13,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step429013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429015⟩, True.intro⟩, step429016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429017 : Forces 13 101 15 [2,1,9,0,8,0,5,13,6,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429018 : Forces 13 101 15 [2,1,9,14,8,0,5,13,6,0,7,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step429019 : Forces 13 101 15 [2,1,9,0,8,14,5,13,6,0,7,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step429020 : Forces 13 101 15 [2,1,9,0,8,0,5,13,6,14,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x44731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step395836 : Forces 13 101 14 [2,1,9,0,8,0,5,13,6,0,7,4] [] Required := by
  refine splitGap ?_ step429017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429018⟩, True.intro⟩, step429019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395837 : Forces 13 101 14 [2,1,9,0,8,0,5,0,6,13,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step332839 : Forces 13 101 13 [2,1,9,0,8,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step395833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395834⟩, True.intro⟩, step395835⟩, True.intro⟩, step395836⟩, True.intro⟩, step395837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237375 : Forces 13 101 12 [2,1,9,0,8,0,5,0,6,0,7,4] [] Required := by
  refine advance 0 3 ?_ step332839
  decide +kernel

theorem step155589 : Forces 13 101 11 [2,1,9,0,8,0,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237375
  decide +kernel

theorem step92340 : Forces 13 101 10 [2,1,9,0,8,0,5,0,6,0,7,4] [] Required := by
  refine advance 1 3 ?_ step155589
  decide +kernel

theorem step92341 : Forces 13 101 10 [2,1,0,9,8,0,5,0,6,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155590 : Forces 13 101 11 [2,1,0,0,8,9,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155591 : Forces 13 101 11 [2,1,10,0,8,9,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332840 : Forces 13 101 13 [2,1,0,10,8,9,5,0,6,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332841 : Forces 13 101 13 [2,1,12,10,8,9,5,0,6,0,7,4] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step332842 : Forces 13 101 13 [2,1,0,10,8,9,5,12,6,0,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step332843 : Forces 13 101 13 [2,1,0,10,8,9,5,0,6,12,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step237376 : Forces 13 101 12 [2,1,0,10,8,9,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step332840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332842⟩, True.intro⟩, step332843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155592 : Forces 13 101 11 [2,1,0,10,8,9,5,0,6,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237376
  decide +kernel

theorem step155593 : Forces 13 101 11 [2,1,0,0,8,9,5,10,6,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155594 : Forces 13 101 11 [2,1,0,0,8,9,5,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step92342 : Forces 13 101 10 [2,1,0,0,8,9,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155591⟩, step155592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155593⟩, True.intro⟩, step155594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92343 : Forces 13 101 10 [2,1,0,0,8,0,5,9,6,0,7,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40a51c992628f34618828c2),(3,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step155595 : Forces 13 101 11 [2,1,0,0,8,0,5,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155596 : Forces 13 101 11 [2,1,10,0,8,0,5,0,6,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332844 : Forces 13 101 13 [2,1,0,10,8,0,5,0,6,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332845 : Forces 13 101 13 [2,1,12,10,8,0,5,0,6,9,7,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step332846 : Forces 13 101 13 [2,1,0,10,8,12,5,0,6,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step332847 : Forces 13 101 13 [2,1,0,10,8,0,5,12,6,9,7,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step237377 : Forces 13 101 12 [2,1,0,10,8,0,5,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step332844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332845⟩, True.intro⟩, True.intro⟩, step332846⟩, True.intro⟩, step332847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155597 : Forces 13 101 11 [2,1,0,10,8,0,5,0,6,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237377
  decide +kernel

theorem step155598 : Forces 13 101 11 [2,1,0,0,8,10,5,0,6,9,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step155599 : Forces 13 101 11 [2,1,0,0,8,0,5,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step92344 : Forces 13 101 10 [2,1,0,0,8,0,5,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step155595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155596⟩, step155597⟩, True.intro⟩, step155598⟩, True.intro⟩, step155599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44818 : Forces 13 101 9 [2,1,0,0,8,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step92339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92340⟩, step92341⟩, True.intro⟩, step92342⟩, True.intro⟩, step92343⟩, True.intro⟩, step92344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92345 : Forces 13 101 10 [2,1,0,0,0,8,5,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step92346 : Forces 13 101 10 [2,1,9,0,0,8,5,0,6,0,7,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step92347 : Forces 13 101 10 [2,1,0,9,0,8,5,0,6,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step155600 : Forces 13 101 11 [2,1,0,0,9,8,5,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155601 : Forces 13 101 11 [2,1,10,0,9,8,5,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155602 : Forces 13 101 11 [2,1,0,10,9,8,5,0,6,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x32629254941c4a0c24418820c2),(1,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step155603 : Forces 13 101 11 [2,1,0,0,9,8,5,10,6,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155604 : Forces 13 101 11 [2,1,0,0,9,8,5,0,6,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step92348 : Forces 13 101 10 [2,1,0,0,9,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155601⟩, step155602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155603⟩, True.intro⟩, step155604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92349 : Forces 13 101 10 [2,1,0,0,0,8,5,9,6,0,7,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92350 : Forces 13 101 10 [2,1,0,0,0,8,5,0,6,9,7,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44819 : Forces 13 101 9 [2,1,0,0,0,8,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step92345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92346⟩, step92347⟩, step92348⟩, True.intro⟩, True.intro⟩, step92349⟩, True.intro⟩, step92350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44820 : Forces 13 101 9 [2,1,0,0,0,0,5,8,6,0,7,4] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step44821 : Forces 13 101 9 [2,1,0,0,0,0,5,0,6,8,7,4] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step19887 : Forces 13 101 8 [2,1,0,0,0,0,5,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step44815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44816⟩, step44817⟩, step44818⟩, step44819⟩, True.intro⟩, step44820⟩, True.intro⟩, step44821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9008 : Forces 13 101 7 [2,1,0,0,0,0,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step19880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19881⟩, step19882⟩, step19883⟩, step19884⟩, True.intro⟩, step19885⟩, True.intro⟩, step19886⟩, step19887⟩, True.intro⟩
  decide +kernel

theorem step19888 : Forces 13 101 8 [2,1,0,0,0,0,5,0,0,6,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19889 : Forces 13 101 8 [2,1,7,0,0,0,5,0,0,6,0,4] [] Required := by
  refine priced 10000 [(769,p 0xc98b51954a41c89e58a41852082102),(769,p 0xc98b5154c841c89e58841842082102),(770,p 0xc96b51544841c79a2108)] ?_
  decide +kernel

theorem step44822 : Forces 13 101 9 [2,1,0,7,0,0,5,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44823 : Forces 13 101 9 [2,1,8,7,0,0,5,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step44824 : Forces 13 101 9 [2,1,0,7,8,0,5,0,0,6,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step92351 : Forces 13 101 10 [2,1,0,7,0,8,5,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92352 : Forces 13 101 10 [2,1,9,7,0,8,5,0,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step92353 : Forces 13 101 10 [2,1,0,7,9,8,5,0,0,6,0,4] [] Required := by
  refine priced 84 [(1,p 0x3262d4659310716830a4144a083c718838c2),(3,p 0x3262d46592d0714830941442083c718838c2),(4,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step92354 : Forces 13 101 10 [2,1,0,7,0,8,5,9,0,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92355 : Forces 13 101 10 [2,1,0,7,0,8,5,0,9,6,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step92356 : Forces 13 101 10 [2,1,0,7,0,8,5,0,0,6,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44825 : Forces 13 101 9 [2,1,0,7,0,8,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step92351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92352⟩, True.intro⟩, step92353⟩, True.intro⟩, True.intro⟩, step92354⟩, step92355⟩, True.intro⟩, step92356⟩, True.intro⟩
  decide +kernel

theorem step92357 : Forces 13 101 10 [2,1,0,7,0,0,5,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92358 : Forces 13 101 10 [2,1,9,7,0,0,5,8,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step92359 : Forces 13 101 10 [2,1,0,7,9,0,5,8,0,6,0,4] [] Required := by
  refine priced 10001 [(333,p 0x3262d464c4a05a4e4c8314418834618830c2),(334,p 0x3262d464c4a0524e4c831439882c518828c2),(333,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92360 : Forces 13 101 10 [2,1,0,7,0,9,5,8,0,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step92361 : Forces 13 101 10 [2,1,0,7,0,0,5,8,9,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step92362 : Forces 13 101 10 [2,1,0,7,0,0,5,8,0,6,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44826 : Forces 13 101 9 [2,1,0,7,0,0,5,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step92357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92358⟩, True.intro⟩, step92359⟩, step92360⟩, True.intro⟩, True.intro⟩, step92361⟩, True.intro⟩, step92362⟩, True.intro⟩
  decide +kernel

theorem step44827 : Forces 13 101 9 [2,1,0,7,0,0,5,0,8,6,0,4] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d264a41c99e39482c518828c2),(371,p 0x64c5a862d254a41c89e394824418820c2),(740,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step92363 : Forces 13 101 10 [2,1,0,7,0,0,5,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92364 : Forces 13 101 10 [2,1,9,7,0,0,5,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step155605 : Forces 13 101 11 [2,1,0,7,9,0,5,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step155606 : Forces 13 101 11 [2,1,10,7,9,0,5,0,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step237378 : Forces 13 101 12 [2,1,0,7,9,10,5,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step237379 : Forces 13 101 12 [2,1,11,7,9,10,5,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237380 : Forces 13 101 12 [2,1,0,7,9,10,5,11,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237381 : Forces 13 101 12 [2,1,0,7,9,10,5,0,11,6,8,4] [] Required := by
  refine priced 6 [(1,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step155607 : Forces 13 101 11 [2,1,0,7,9,10,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step237378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237380⟩, step237381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155608 : Forces 13 101 11 [2,1,0,7,9,0,5,10,0,6,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155609 : Forces 13 101 11 [2,1,0,7,9,0,5,0,10,6,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step92365 : Forces 13 101 10 [2,1,0,7,9,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step155605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155606⟩, True.intro⟩, True.intro⟩, step155607⟩, True.intro⟩, step155608⟩, step155609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92366 : Forces 13 101 10 [2,1,0,7,0,9,5,0,0,6,8,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step92367 : Forces 13 101 10 [2,1,0,7,0,0,5,9,0,6,8,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92368 : Forces 13 101 10 [2,1,0,7,0,0,5,0,9,6,8,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44828 : Forces 13 101 9 [2,1,0,7,0,0,5,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step92363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92364⟩, True.intro⟩, step92365⟩, step92366⟩, True.intro⟩, step92367⟩, step92368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19890 : Forces 13 101 8 [2,1,0,7,0,0,5,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step44822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44823⟩, True.intro⟩, step44824⟩, step44825⟩, True.intro⟩, step44826⟩, step44827⟩, True.intro⟩, step44828⟩, True.intro⟩
  decide +kernel

end Pure13L101
