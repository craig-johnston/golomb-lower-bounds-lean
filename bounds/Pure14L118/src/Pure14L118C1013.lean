import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42555 : Forces 14 118 11 [3,1,0,0,0,0,6,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step42556 : Forces 14 118 11 [3,1,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step81295 : Forces 14 118 12 [3,1,0,10,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step81296 : Forces 14 118 12 [3,1,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step129372 : Forces 14 118 13 [3,1,0,10,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129373 : Forces 14 118 13 [3,1,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158833 : Forces 14 118 14 [3,1,0,10,11,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158834 : Forces 14 118 14 [3,1,13,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158835 : Forces 14 118 14 [3,1,0,10,11,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158836 : Forces 14 118 14 [3,1,0,10,11,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step129374 : Forces 14 118 13 [3,1,0,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158835⟩, True.intro⟩, step158836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158837 : Forces 14 118 14 [3,1,0,10,11,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158838 : Forces 14 118 14 [3,1,13,10,11,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180337 : Forces 14 118 16 [3,1,0,10,11,13,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180338 : Forces 14 118 16 [3,1,15,10,11,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180339 : Forces 14 118 16 [3,1,0,10,11,13,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172734 : Forces 14 118 15 [3,1,0,10,11,13,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158839 : Forces 14 118 14 [3,1,0,10,11,13,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172734
  decide +kernel

theorem step158840 : Forces 14 118 14 [3,1,0,10,11,0,6,12,8,13,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step129375 : Forces 14 118 13 [3,1,0,10,11,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158838⟩, True.intro⟩, True.intro⟩, step158839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129376 : Forces 14 118 13 [3,1,0,10,11,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step81297 : Forces 14 118 12 [3,1,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129373⟩, True.intro⟩, True.intro⟩, step129374⟩, True.intro⟩, step129375⟩, True.intro⟩, step129376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129377 : Forces 14 118 13 [3,1,0,10,0,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129378 : Forces 14 118 13 [3,1,12,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158841 : Forces 14 118 14 [3,1,0,10,12,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158842 : Forces 14 118 14 [3,1,13,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180340 : Forces 14 118 16 [3,1,0,10,12,11,6,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180341 : Forces 14 118 16 [3,1,15,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180342 : Forces 14 118 16 [3,1,0,10,12,11,6,13,8,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step172735 : Forces 14 118 15 [3,1,0,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158843 : Forces 14 118 14 [3,1,0,10,12,11,6,13,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172735
  decide +kernel

theorem step158844 : Forces 14 118 14 [3,1,0,10,12,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step129379 : Forces 14 118 13 [3,1,0,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158843⟩, True.intro⟩, step158844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158845 : Forces 14 118 14 [3,1,0,10,0,11,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158846 : Forces 14 118 14 [3,1,13,10,0,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180343 : Forces 14 118 16 [3,1,0,10,13,11,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180344 : Forces 14 118 16 [3,1,15,10,13,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180345 : Forces 14 118 16 [3,1,0,10,13,11,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172736 : Forces 14 118 15 [3,1,0,10,13,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158847 : Forces 14 118 14 [3,1,0,10,13,11,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172736
  decide +kernel

theorem step158848 : Forces 14 118 14 [3,1,0,10,0,11,6,12,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129380 : Forces 14 118 13 [3,1,0,10,0,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158846⟩, True.intro⟩, step158847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129381 : Forces 14 118 13 [3,1,0,10,0,11,6,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81298 : Forces 14 118 12 [3,1,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129378⟩, True.intro⟩, step129379⟩, True.intro⟩, True.intro⟩, step129380⟩, True.intro⟩, step129381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129382 : Forces 14 118 13 [3,1,0,10,0,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step129383 : Forces 14 118 13 [3,1,12,10,0,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158849 : Forces 14 118 14 [3,1,0,10,12,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158850 : Forces 14 118 14 [3,1,13,10,12,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158851 : Forces 14 118 14 [3,1,0,10,12,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158852 : Forces 14 118 14 [3,1,0,10,12,0,6,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step129384 : Forces 14 118 13 [3,1,0,10,12,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158850⟩, True.intro⟩, True.intro⟩, step158851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158853 : Forces 14 118 14 [3,1,0,10,0,12,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158854 : Forces 14 118 14 [3,1,13,10,0,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158855 : Forces 14 118 14 [3,1,0,10,13,12,6,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step158856 : Forces 14 118 14 [3,1,0,10,0,12,6,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129385 : Forces 14 118 13 [3,1,0,10,0,12,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158854⟩, True.intro⟩, step158855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129386 : Forces 14 118 13 [3,1,0,10,0,0,6,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step81299 : Forces 14 118 12 [3,1,0,10,0,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129383⟩, True.intro⟩, step129384⟩, step129385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81300 : Forces 14 118 12 [3,1,0,10,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42557 : Forces 14 118 11 [3,1,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step81295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81296⟩, True.intro⟩, step81297⟩, step81298⟩, True.intro⟩, step81299⟩, True.intro⟩, step81300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81301 : Forces 14 118 12 [3,1,0,0,10,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step81302 : Forces 14 118 12 [3,1,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(182,p 0x1b35492a4a0e44731478a41852082902),(545,p 0x1b2d49264a0e44731478a41852082902),(182,p 0x1b2d49264a0e44731458a41852082902),(1273,p 0xa52889083863182108),(2727,p 0x14a508420318c)] ?_
  decide +kernel

theorem step129387 : Forces 14 118 13 [3,1,0,11,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129388 : Forces 14 118 13 [3,1,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158857 : Forces 14 118 14 [3,1,0,11,10,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158858 : Forces 14 118 14 [3,1,13,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158859 : Forces 14 118 14 [3,1,0,11,10,12,6,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158860 : Forces 14 118 14 [3,1,0,11,10,12,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step129389 : Forces 14 118 13 [3,1,0,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158859⟩, True.intro⟩, step158860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158861 : Forces 14 118 14 [3,1,0,11,10,0,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158862 : Forces 14 118 14 [3,1,13,11,10,0,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180346 : Forces 14 118 16 [3,1,0,11,10,13,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180347 : Forces 14 118 16 [3,1,15,11,10,13,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180348 : Forces 14 118 16 [3,1,0,11,10,13,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172737 : Forces 14 118 15 [3,1,0,11,10,13,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158863 : Forces 14 118 14 [3,1,0,11,10,13,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172737
  decide +kernel

theorem step158864 : Forces 14 118 14 [3,1,0,11,10,0,6,12,8,13,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step129390 : Forces 14 118 13 [3,1,0,11,10,0,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158862⟩, True.intro⟩, True.intro⟩, step158863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129391 : Forces 14 118 13 [3,1,0,11,10,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step81303 : Forces 14 118 12 [3,1,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129388⟩, True.intro⟩, True.intro⟩, step129389⟩, True.intro⟩, step129390⟩, True.intro⟩, step129391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129392 : Forces 14 118 13 [3,1,0,0,10,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step129393 : Forces 14 118 13 [3,1,12,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158865 : Forces 14 118 14 [3,1,0,12,10,11,6,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158866 : Forces 14 118 14 [3,1,13,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158867 : Forces 14 118 14 [3,1,0,12,10,11,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step158868 : Forces 14 118 14 [3,1,0,12,10,11,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step129394 : Forces 14 118 13 [3,1,0,12,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158867⟩, True.intro⟩, step158868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158869 : Forces 14 118 14 [3,1,0,0,10,11,6,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step158870 : Forces 14 118 14 [3,1,13,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180349 : Forces 14 118 16 [3,1,0,13,10,11,6,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180350 : Forces 14 118 16 [3,1,15,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180351 : Forces 14 118 16 [3,1,0,13,10,11,6,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172738 : Forces 14 118 15 [3,1,0,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158871 : Forces 14 118 14 [3,1,0,13,10,11,6,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172738
  decide +kernel

theorem step158872 : Forces 14 118 14 [3,1,0,0,10,11,6,12,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129395 : Forces 14 118 13 [3,1,0,0,10,11,6,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158870⟩, step158871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129396 : Forces 14 118 13 [3,1,0,0,10,11,6,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step81304 : Forces 14 118 12 [3,1,0,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129393⟩, step129394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129395⟩, True.intro⟩, step129396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129397 : Forces 14 118 13 [3,1,0,0,10,0,6,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step129398 : Forces 14 118 13 [3,1,12,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158873 : Forces 14 118 14 [3,1,0,12,10,0,6,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step158874 : Forces 14 118 14 [3,1,13,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158875 : Forces 14 118 14 [3,1,0,12,10,13,6,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158876 : Forces 14 118 14 [3,1,0,12,10,0,6,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step129399 : Forces 14 118 13 [3,1,0,12,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158874⟩, True.intro⟩, True.intro⟩, step158875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129400 : Forces 14 118 13 [3,1,0,0,10,12,6,11,8,0,9,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step129401 : Forces 14 118 13 [3,1,0,0,10,0,6,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step81305 : Forces 14 118 12 [3,1,0,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129398⟩, step129399⟩, True.intro⟩, step129400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81306 : Forces 14 118 12 [3,1,0,0,10,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step42558 : Forces 14 118 11 [3,1,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step81301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81302⟩, step81303⟩, True.intro⟩, step81304⟩, True.intro⟩, step81305⟩, True.intro⟩, step81306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42559 : Forces 14 118 11 [3,1,0,0,0,10,6,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step42560 : Forces 14 118 11 [3,1,0,0,0,0,6,10,8,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step42561 : Forces 14 118 11 [3,1,0,0,0,0,6,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step22534 : Forces 14 118 10 [3,1,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42556⟩, step42557⟩, step42558⟩, step42559⟩, True.intro⟩, step42560⟩, True.intro⟩, step42561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22535 : Forces 14 118 10 [3,1,0,0,0,0,6,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step22536 : Forces 14 118 10 [3,1,9,0,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(513,p 0xd9ab51b54a41c8a268a41852082902),(256,p 0xd9ab51754a41c89e58a41852082102),(513,p 0xd9ab5154c941c89e58841842082102),(513,p 0x5ad64c84207962108),(513,p 0x4c84207962108),(513,p 0x1321081a294a),(256,p 0x294a)] ?_
  decide +kernel

theorem step22537 : Forces 14 118 10 [3,1,0,9,0,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xd9ab51b54a41c9a239482c518828c2),(666,p 0xd9ab51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step42562 : Forces 14 118 11 [3,1,0,0,9,0,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step129402 : Forces 14 118 13 [3,1,10,0,9,0,6,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step129403 : Forces 14 118 13 [3,1,10,12,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step158877 : Forces 14 118 14 [3,1,10,0,9,12,6,0,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step158878 : Forces 14 118 14 [3,1,10,13,9,12,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step158879 : Forces 14 118 14 [3,1,10,0,9,12,6,13,0,8,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a8b94940a49c68a41852082902),(1053,p 0x6cd5a8a92940949c58841842082102),(2105,p 0x4a52)] ?_
  decide +kernel

theorem step158880 : Forces 14 118 14 [3,1,10,0,9,12,6,0,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step158881 : Forces 14 118 14 [3,1,10,0,9,12,6,0,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step129404 : Forces 14 118 13 [3,1,10,0,9,12,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step158877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158879⟩, step158880⟩, True.intro⟩, step158881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129405 : Forces 14 118 13 [3,1,10,0,9,0,6,12,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step129406 : Forces 14 118 13 [3,1,10,0,9,0,6,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step129407 : Forces 14 118 13 [3,1,10,0,9,0,6,0,0,8,12,5,2] [] Required := by
  refine priced 10000 [(588,p 0xcaa4a0e44731458a41852082102),(1177,p 0x55321071e398a2c420c2104),(1176,p 0x2a89083873182108)] ?_
  decide +kernel

theorem step81307 : Forces 14 118 12 [3,1,10,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129403⟩, True.intro⟩, step129404⟩, True.intro⟩, step129405⟩, step129406⟩, True.intro⟩, step129407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42563 : Forces 14 118 11 [3,1,10,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step81307
  decide +kernel

theorem step42564 : Forces 14 118 11 [3,1,0,10,9,0,6,0,0,8,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x6cd5a8daa520e4c831441882c518828c2),(566,p 0x6cd5a8daa520e44831439882c518828c2),(189,p 0x6cd5a8baa4a0e44831439882c518820c2),(189,p 0x16b588420318c)] ?_
  decide +kernel

theorem step81308 : Forces 14 118 12 [3,1,0,0,9,10,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step158882 : Forces 14 118 14 [3,1,11,0,9,10,6,0,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step158883 : Forces 14 118 14 [3,1,11,13,9,10,6,0,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step158884 : Forces 14 118 14 [3,1,11,0,9,10,6,13,0,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step172739 : Forces 14 118 15 [3,1,11,0,9,10,6,0,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step172740 : Forces 14 118 15 [3,1,11,14,9,10,6,0,13,8,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step186346 : Forces 14 118 18 [3,1,11,0,9,10,6,14,13,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186347 : Forces 14 118 18 [3,1,11,17,9,10,6,14,13,8,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step186348 : Forces 14 118 18 [3,1,11,0,9,10,6,14,13,8,17,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step184660 : Forces 14 118 17 [3,1,11,0,9,10,6,14,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step186346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180352 : Forces 14 118 16 [3,1,11,0,9,10,6,14,13,8,0,5,2] [] Required := by
  refine advance 5 7 ?_ step184660
  decide +kernel

theorem step172741 : Forces 14 118 15 [3,1,11,0,9,10,6,14,13,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180352
  decide +kernel

theorem step172742 : Forces 14 118 15 [3,1,11,0,9,10,6,0,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step158885 : Forces 14 118 14 [3,1,11,0,9,10,6,0,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step172739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172741⟩, True.intro⟩, True.intro⟩, step172742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158886 : Forces 14 118 14 [3,1,11,0,9,10,6,0,0,8,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xaa2420e2106162106)] ?_
  decide +kernel

theorem step129408 : Forces 14 118 13 [3,1,11,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step158882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158884⟩, step158885⟩, True.intro⟩, step158886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81309 : Forces 14 118 12 [3,1,11,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step129408
  decide +kernel

theorem step81310 : Forces 14 118 12 [3,1,0,11,9,10,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(649,p 0x366ad46d5290712830841442082c518828c2),(260,p 0x1b356a36a928388418420a2c518828c2),(130,p 0x1b356a2ea928388418420a2c518820c2),(130,p 0x1b356a2e9928388418420a24418820c2)] ?_
  decide +kernel

theorem step129409 : Forces 14 118 13 [3,1,0,0,9,10,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129410 : Forces 14 118 13 [3,1,12,0,9,10,6,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step129411 : Forces 14 118 13 [3,1,0,12,9,10,6,11,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step158887 : Forces 14 118 14 [3,1,0,0,9,10,6,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step158888 : Forces 14 118 14 [3,1,13,0,9,10,6,11,12,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step158889 : Forces 14 118 14 [3,1,0,13,9,10,6,11,12,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step158890 : Forces 14 118 14 [3,1,0,0,9,10,6,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step129412 : Forces 14 118 13 [3,1,0,0,9,10,6,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step158887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158888⟩, step158889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129413 : Forces 14 118 13 [3,1,0,0,9,10,6,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step81311 : Forces 14 118 12 [3,1,0,0,9,10,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129410⟩, step129411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129412⟩, True.intro⟩, step129413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81312 : Forces 14 118 12 [3,1,0,0,9,10,6,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81313 : Forces 14 118 12 [3,1,0,0,9,10,6,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42565 : Forces 14 118 11 [3,1,0,0,9,10,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81309⟩, step81310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81311⟩, step81312⟩, True.intro⟩, step81313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81314 : Forces 14 118 12 [3,1,0,0,9,0,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81315 : Forces 14 118 12 [3,1,11,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a04a4e44731458841842082102),(1053,p 0x94a4318c)] ?_
  decide +kernel

theorem step81316 : Forces 14 118 12 [3,1,0,11,9,0,6,10,0,8,0,5,2] [] Required := by
  refine priced 9999 [(333,p 0x366ad46cb4a0524e4c831439882c518828c2),(334,p 0x366ad464a4a0524e4c831439882c518828c2),(666,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step129414 : Forces 14 118 13 [3,1,0,0,9,11,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129415 : Forces 14 118 13 [3,1,12,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129416 : Forces 14 118 13 [3,1,0,12,9,11,6,10,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step129417 : Forces 14 118 13 [3,1,0,0,9,11,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step129418 : Forces 14 118 13 [3,1,0,0,9,11,6,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step81317 : Forces 14 118 12 [3,1,0,0,9,11,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129415⟩, step129416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129417⟩, True.intro⟩, step129418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81318 : Forces 14 118 12 [3,1,0,0,9,0,6,10,11,8,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81319 : Forces 14 118 12 [3,1,0,0,9,0,6,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42566 : Forces 14 118 11 [3,1,0,0,9,0,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81315⟩, step81316⟩, True.intro⟩, step81317⟩, True.intro⟩, True.intro⟩, step81318⟩, True.intro⟩, step81319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42567 : Forces 14 118 11 [3,1,0,0,9,0,6,0,10,8,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step42568 : Forces 14 118 11 [3,1,0,0,9,0,6,0,0,8,10,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f2c518828c2),(357,p 0x154c941c88e628b24418820c2),(358,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step22538 : Forces 14 118 10 [3,1,0,0,9,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42563⟩, step42564⟩, True.intro⟩, step42565⟩, True.intro⟩, step42566⟩, step42567⟩, True.intro⟩, step42568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42569 : Forces 14 118 11 [3,1,0,0,0,9,6,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step42570 : Forces 14 118 11 [3,1,10,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa420e21061e58841842082102),(1428,p 0x16b59521081a2108),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step42571 : Forces 14 118 11 [3,1,0,10,0,9,6,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81320 : Forces 14 118 12 [3,1,0,0,10,9,6,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step81321 : Forces 14 118 12 [3,1,11,0,10,9,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81322 : Forces 14 118 12 [3,1,0,11,10,9,6,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(649,p 0x366ad46d5290712830841442082c518828c2),(260,p 0x1b356a36a928388418420a2c518828c2),(130,p 0x1b356a2ea928388418420a2c518820c2),(130,p 0x1b356a2e9928388418420a24418820c2)] ?_
  decide +kernel

theorem step129419 : Forces 14 118 13 [3,1,0,0,10,9,6,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129420 : Forces 14 118 13 [3,1,12,0,10,9,6,11,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step129421 : Forces 14 118 13 [3,1,0,12,10,9,6,11,0,8,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129422 : Forces 14 118 13 [3,1,0,0,10,9,6,11,12,8,0,5,2] [] Required := by
  refine priced 9999 [(408,p 0x366ad4356916b40f34618828c2),(816,p 0x1b356a16b48d24418820c2),(205,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step129423 : Forces 14 118 13 [3,1,0,0,10,9,6,11,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step81323 : Forces 14 118 12 [3,1,0,0,10,9,6,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129420⟩, step129421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129422⟩, True.intro⟩, step129423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81324 : Forces 14 118 12 [3,1,0,0,10,9,6,0,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step81325 : Forces 14 118 12 [3,1,0,0,10,9,6,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42572 : Forces 14 118 11 [3,1,0,0,10,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81321⟩, step81322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81323⟩, step81324⟩, True.intro⟩, step81325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81326 : Forces 14 118 12 [3,1,0,0,0,9,6,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step81327 : Forces 14 118 12 [3,1,11,0,0,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81328 : Forces 14 118 12 [3,1,0,11,0,9,6,10,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad46ca4a0524e25262239482c518828c2),(666,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step129424 : Forces 14 118 13 [3,1,0,0,11,9,6,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129425 : Forces 14 118 13 [3,1,12,0,11,9,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step129426 : Forces 14 118 13 [3,1,0,12,11,9,6,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129427 : Forces 14 118 13 [3,1,0,0,11,9,6,10,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step129428 : Forces 14 118 13 [3,1,0,0,11,9,6,10,0,8,12,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step81329 : Forces 14 118 12 [3,1,0,0,11,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129425⟩, step129426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129427⟩, True.intro⟩, step129428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81330 : Forces 14 118 12 [3,1,0,0,0,9,6,10,11,8,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step81331 : Forces 14 118 12 [3,1,0,0,0,9,6,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step42573 : Forces 14 118 11 [3,1,0,0,0,9,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81327⟩, step81328⟩, step81329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81330⟩, True.intro⟩, step81331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81332 : Forces 14 118 12 [3,1,0,0,0,9,6,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step81333 : Forces 14 118 12 [3,1,11,0,0,9,6,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step81334 : Forces 14 118 12 [3,1,0,11,0,9,6,0,10,8,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81335 : Forces 14 118 12 [3,1,0,0,11,9,6,0,10,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x366ad435692a520e250610828f2c518828c2),(1,p 0x366ad435692a520e250610828f2c518820c2),(1,p 0xc5ac89083891c318818c2)] ?_
  decide +kernel

theorem step81336 : Forces 14 118 12 [3,1,0,0,0,9,6,11,10,8,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step81337 : Forces 14 118 12 [3,1,0,0,0,9,6,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42574 : Forces 14 118 11 [3,1,0,0,0,9,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step81332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81333⟩, step81334⟩, step81335⟩, True.intro⟩, True.intro⟩, step81336⟩, True.intro⟩, True.intro⟩, step81337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42575 : Forces 14 118 11 [3,1,0,0,0,9,6,0,0,8,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22539 : Forces 14 118 10 [3,1,0,0,0,9,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42570⟩, step42571⟩, step42572⟩, True.intro⟩, True.intro⟩, step42573⟩, step42574⟩, True.intro⟩, step42575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42576 : Forces 14 118 11 [3,1,0,0,0,0,6,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step42577 : Forces 14 118 11 [3,1,10,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c89e68841842082102),(834,p 0x6cd5a8a94940949c89e58841842082102),(833,p 0x94a46962108)] ?_
  decide +kernel

theorem step42578 : Forces 14 118 11 [3,1,0,10,0,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step81338 : Forces 14 118 12 [3,1,0,0,10,0,6,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step81339 : Forces 14 118 12 [3,1,11,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step81340 : Forces 14 118 12 [3,1,0,11,10,0,6,9,0,8,0,5,2] [] Required := by
  refine priced 9999 [(333,p 0x366ad46cb4a0524e4c831439882c518828c2),(334,p 0x366ad464a4a0524e4c831439882c518828c2),(666,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step129429 : Forces 14 118 13 [3,1,0,0,10,11,6,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step129430 : Forces 14 118 13 [3,1,12,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xd9ab517292814938949868a41852082102),(1,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step129431 : Forces 14 118 13 [3,1,0,12,10,11,6,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(286,p 0x6cd5a8d96940a49c524c2c518828c2),(285,p 0x6cd5a8b94940a49c4a4c2c518820c2),(858,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step129432 : Forces 14 118 13 [3,1,0,0,10,11,6,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step129433 : Forces 14 118 13 [3,1,0,0,10,11,6,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step81341 : Forces 14 118 12 [3,1,0,0,10,11,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step129429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129430⟩, step129431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129432⟩, True.intro⟩, step129433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81342 : Forces 14 118 12 [3,1,0,0,10,0,6,9,11,8,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x1b356a1ab48b5a0992628f2c518828c2),(344,p 0xd9ab50d5a4990628d2c518828c2),(345,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step81343 : Forces 14 118 12 [3,1,0,0,10,0,6,9,0,8,11,5,2] [] Required := by
  refine priced 9999 [(526,p 0xd96940a49c990628f2c518828c2),(1053,p 0xa92940949c88e628b24418818c2)] ?_
  decide +kernel

theorem step42579 : Forces 14 118 11 [3,1,0,0,10,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step81338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81339⟩, step81340⟩, True.intro⟩, step81341⟩, True.intro⟩, True.intro⟩, step81342⟩, True.intro⟩, step81343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42580 : Forces 14 118 11 [3,1,0,0,0,10,6,9,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step42581 : Forces 14 118 11 [3,1,0,0,0,0,6,9,10,8,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab49344f2c518828c2),(357,p 0xd98b5113cb24418820c2),(358,p 0xd98b5113cb24318818c2)] ?_
  decide +kernel

theorem step42582 : Forces 14 118 11 [3,1,0,0,0,0,6,9,0,8,10,5,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step22540 : Forces 14 118 10 [3,1,0,0,0,0,6,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step42576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42577⟩, step42578⟩, step42579⟩, step42580⟩, True.intro⟩, True.intro⟩, step42581⟩, True.intro⟩, step42582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22541 : Forces 14 118 10 [3,1,0,0,0,0,6,0,9,8,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step22542 : Forces 14 118 10 [3,1,0,0,0,0,6,0,0,8,9,5,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step12147 : Forces 14 118 9 [3,1,0,0,0,0,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22536⟩, step22537⟩, step22538⟩, step22539⟩, True.intro⟩, step22540⟩, step22541⟩, True.intro⟩, step22542⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
