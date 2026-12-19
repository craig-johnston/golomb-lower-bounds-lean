import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22991 : Forces 13 101 9 [1,2,0,0,0,0,7,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22992 : Forces 13 101 9 [1,2,8,0,0,0,7,0,6,0,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step102230 : Forces 13 101 11 [1,2,0,8,0,0,7,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step102231 : Forces 13 101 11 [1,2,10,8,0,0,7,0,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step168329 : Forces 13 101 12 [1,2,0,8,10,0,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168330 : Forces 13 101 12 [1,2,11,8,10,0,7,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step168331 : Forces 13 101 12 [1,2,0,8,10,11,7,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step168332 : Forces 13 101 12 [1,2,0,8,10,0,7,11,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255623 : Forces 13 101 13 [1,2,0,8,10,0,7,0,6,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255624 : Forces 13 101 13 [1,2,12,8,10,0,7,0,6,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step350106 : Forces 13 101 14 [1,2,0,8,10,12,7,0,6,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350107 : Forces 13 101 14 [1,2,13,8,10,12,7,0,6,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350108 : Forces 13 101 14 [1,2,0,8,10,12,7,13,6,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step255625 : Forces 13 101 13 [1,2,0,8,10,12,7,0,6,11,4,5] [] Required := by
  refine splitGap ?_ step350106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255626 : Forces 13 101 13 [1,2,0,8,10,0,7,12,6,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step168333 : Forces 13 101 12 [1,2,0,8,10,0,7,0,6,11,4,5] [] Required := by
  refine splitGap ?_ step255623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255624⟩, True.intro⟩, True.intro⟩, step255625⟩, True.intro⟩, step255626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102232 : Forces 13 101 11 [1,2,0,8,10,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168330⟩, True.intro⟩, True.intro⟩, step168331⟩, True.intro⟩, step168332⟩, True.intro⟩, step168333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168334 : Forces 13 101 12 [1,2,0,8,0,10,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168335 : Forces 13 101 12 [1,2,11,8,0,10,7,0,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step255627 : Forces 13 101 13 [1,2,0,8,11,10,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255628 : Forces 13 101 13 [1,2,12,8,11,10,7,0,6,0,4,5] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step255629 : Forces 13 101 13 [1,2,0,8,11,10,7,12,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step255630 : Forces 13 101 13 [1,2,0,8,11,10,7,0,6,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step168336 : Forces 13 101 12 [1,2,0,8,11,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255629⟩, True.intro⟩, step255630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168337 : Forces 13 101 12 [1,2,0,8,0,10,7,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168338 : Forces 13 101 12 [1,2,0,8,0,10,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102233 : Forces 13 101 11 [1,2,0,8,0,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168335⟩, True.intro⟩, step168336⟩, True.intro⟩, True.intro⟩, step168337⟩, True.intro⟩, step168338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168339 : Forces 13 101 12 [1,2,0,8,0,0,7,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168340 : Forces 13 101 12 [1,2,11,8,0,0,7,10,6,0,4,5] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step255631 : Forces 13 101 13 [1,2,0,8,11,0,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255632 : Forces 13 101 13 [1,2,12,8,11,0,7,10,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255633 : Forces 13 101 13 [1,2,0,8,11,12,7,10,6,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255634 : Forces 13 101 13 [1,2,0,8,11,0,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168341 : Forces 13 101 12 [1,2,0,8,11,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255632⟩, True.intro⟩, True.intro⟩, step255633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255635 : Forces 13 101 13 [1,2,0,8,0,11,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255636 : Forces 13 101 13 [1,2,12,8,0,11,7,10,6,0,4,5] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step255637 : Forces 13 101 13 [1,2,0,8,12,11,7,10,6,0,4,5] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step255638 : Forces 13 101 13 [1,2,0,8,0,11,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168342 : Forces 13 101 12 [1,2,0,8,0,11,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255636⟩, True.intro⟩, step255637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168343 : Forces 13 101 12 [1,2,0,8,0,0,7,10,6,11,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102234 : Forces 13 101 11 [1,2,0,8,0,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168340⟩, True.intro⟩, step168341⟩, step168342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102235 : Forces 13 101 11 [1,2,0,8,0,0,7,0,6,10,4,5] [] Required := by
  refine priced 10002 [(833,p 0x5c941c89e314824418820c2),(834,p 0x54941c79e314824418820c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step51370 : Forces 13 101 10 [1,2,0,8,0,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102231⟩, True.intro⟩, step102232⟩, step102233⟩, True.intro⟩, step102234⟩, True.intro⟩, step102235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22993 : Forces 13 101 9 [1,2,0,8,0,0,7,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51370
  decide +kernel

theorem step102236 : Forces 13 101 11 [1,2,0,0,8,0,7,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step168344 : Forces 13 101 12 [1,2,10,0,8,0,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step168345 : Forces 13 101 12 [1,2,10,11,8,0,7,0,6,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step404444 : Forces 13 101 15 [1,2,10,0,8,11,7,0,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404445 : Forces 13 101 15 [1,2,10,14,8,11,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step432428 : Forces 13 101 16 [1,2,10,0,8,11,7,14,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432429 : Forces 13 101 16 [1,2,10,15,8,11,7,14,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step432430 : Forces 13 101 16 [1,2,10,0,8,11,7,14,6,15,4,5] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step404446 : Forces 13 101 15 [1,2,10,0,8,11,7,14,6,0,4,5] [] Required := by
  refine splitGap ?_ step432428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404447 : Forces 13 101 15 [1,2,10,0,8,11,7,0,6,14,4,5] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step350109 : Forces 13 101 14 [1,2,10,0,8,11,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step404444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404446⟩, True.intro⟩, step404447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255639 : Forces 13 101 13 [1,2,10,0,8,11,7,0,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step350109
  decide +kernel

theorem step168346 : Forces 13 101 12 [1,2,10,0,8,11,7,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step255639
  decide +kernel

theorem step404448 : Forces 13 101 15 [1,2,10,0,8,0,7,11,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404449 : Forces 13 101 15 [1,2,10,14,8,0,7,11,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step432431 : Forces 13 101 16 [1,2,10,0,8,14,7,11,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444569 : Forces 13 101 17 [1,2,10,15,8,14,7,11,6,0,4,5] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step444570 : Forces 13 101 17 [1,2,10,15,8,14,7,11,6,16,4,5] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step432432 : Forces 13 101 16 [1,2,10,15,8,14,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step444569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432433 : Forces 13 101 16 [1,2,10,0,8,14,7,11,6,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step404450 : Forces 13 101 15 [1,2,10,0,8,14,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step432431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404451 : Forces 13 101 15 [1,2,10,0,8,0,7,11,6,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step350110 : Forces 13 101 14 [1,2,10,0,8,0,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step404448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404449⟩, True.intro⟩, step404450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255640 : Forces 13 101 13 [1,2,10,0,8,0,7,11,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step350110
  decide +kernel

theorem step168347 : Forces 13 101 12 [1,2,10,0,8,0,7,11,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step255640
  decide +kernel

theorem step168348 : Forces 13 101 12 [1,2,10,0,8,0,7,0,6,11,4,5] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step102237 : Forces 13 101 11 [1,2,10,0,8,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168345⟩, True.intro⟩, step168346⟩, True.intro⟩, step168347⟩, True.intro⟩, step168348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168349 : Forces 13 101 12 [1,2,0,10,8,0,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168350 : Forces 13 101 12 [1,2,11,10,8,0,7,0,6,0,4,5] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step168351 : Forces 13 101 12 [1,2,0,10,8,11,7,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step168352 : Forces 13 101 12 [1,2,0,10,8,0,7,11,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step255641 : Forces 13 101 13 [1,2,0,10,8,0,7,0,6,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step255642 : Forces 13 101 13 [1,2,12,10,8,0,7,0,6,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step255643 : Forces 13 101 13 [1,2,0,10,8,12,7,0,6,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step255644 : Forces 13 101 13 [1,2,0,10,8,0,7,12,6,11,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step168353 : Forces 13 101 12 [1,2,0,10,8,0,7,0,6,11,4,5] [] Required := by
  refine splitGap ?_ step255641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255642⟩, True.intro⟩, True.intro⟩, step255643⟩, True.intro⟩, step255644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102238 : Forces 13 101 11 [1,2,0,10,8,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168350⟩, True.intro⟩, True.intro⟩, step168351⟩, True.intro⟩, step168352⟩, True.intro⟩, step168353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168354 : Forces 13 101 12 [1,2,0,0,8,10,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255645 : Forces 13 101 13 [1,2,11,0,8,10,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255646 : Forces 13 101 13 [1,2,11,12,8,10,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255647 : Forces 13 101 13 [1,2,11,0,8,10,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255648 : Forces 13 101 13 [1,2,11,0,8,10,7,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168355 : Forces 13 101 12 [1,2,11,0,8,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255647⟩, True.intro⟩, step255648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255649 : Forces 13 101 13 [1,2,0,11,8,10,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255650 : Forces 13 101 13 [1,2,12,11,8,10,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255651 : Forces 13 101 13 [1,2,0,11,8,10,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255652 : Forces 13 101 13 [1,2,0,11,8,10,7,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168356 : Forces 13 101 12 [1,2,0,11,8,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255651⟩, True.intro⟩, step255652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168357 : Forces 13 101 12 [1,2,0,0,8,10,7,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168358 : Forces 13 101 12 [1,2,0,0,8,10,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102239 : Forces 13 101 11 [1,2,0,0,8,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168355⟩, step168356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168357⟩, True.intro⟩, step168358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168359 : Forces 13 101 12 [1,2,0,0,8,0,7,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step255653 : Forces 13 101 13 [1,2,11,0,8,0,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step255654 : Forces 13 101 13 [1,2,11,12,8,0,7,10,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step432434 : Forces 13 101 16 [1,2,11,0,8,12,7,10,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432435 : Forces 13 101 16 [1,2,11,15,8,12,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step432436 : Forces 13 101 16 [1,2,11,0,8,12,7,10,6,15,4,5] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step404452 : Forces 13 101 15 [1,2,11,0,8,12,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step432434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350111 : Forces 13 101 14 [1,2,11,0,8,12,7,10,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404452
  decide +kernel

theorem step255655 : Forces 13 101 13 [1,2,11,0,8,12,7,10,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step350111
  decide +kernel

theorem step255656 : Forces 13 101 13 [1,2,11,0,8,0,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168360 : Forces 13 101 12 [1,2,11,0,8,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255654⟩, True.intro⟩, step255655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255657 : Forces 13 101 13 [1,2,0,11,8,0,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step255658 : Forces 13 101 13 [1,2,12,11,8,0,7,10,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255659 : Forces 13 101 13 [1,2,0,11,8,12,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step255660 : Forces 13 101 13 [1,2,0,11,8,0,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168361 : Forces 13 101 12 [1,2,0,11,8,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255658⟩, True.intro⟩, True.intro⟩, step255659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255661 : Forces 13 101 13 [1,2,0,0,8,11,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step350112 : Forces 13 101 14 [1,2,12,0,8,11,7,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step350113 : Forces 13 101 14 [1,2,12,13,8,11,7,10,6,0,4,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step350114 : Forces 13 101 14 [1,2,12,0,8,11,7,10,6,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step255662 : Forces 13 101 13 [1,2,12,0,8,11,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step350112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350115 : Forces 13 101 14 [1,2,0,12,8,11,7,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350116 : Forces 13 101 14 [1,2,13,12,8,11,7,10,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350117 : Forces 13 101 14 [1,2,0,12,8,11,7,10,6,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step255663 : Forces 13 101 13 [1,2,0,12,8,11,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step350115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255664 : Forces 13 101 13 [1,2,0,0,8,11,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168362 : Forces 13 101 12 [1,2,0,0,8,11,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255662⟩, step255663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168363 : Forces 13 101 12 [1,2,0,0,8,0,7,10,6,11,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102240 : Forces 13 101 11 [1,2,0,0,8,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168360⟩, step168361⟩, True.intro⟩, step168362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102241 : Forces 13 101 11 [1,2,0,0,8,0,7,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51371 : Forces 13 101 10 [1,2,0,0,8,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102237⟩, step102238⟩, True.intro⟩, step102239⟩, True.intro⟩, step102240⟩, True.intro⟩, step102241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22994 : Forces 13 101 9 [1,2,0,0,8,0,7,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51371
  decide +kernel

theorem step102242 : Forces 13 101 11 [1,2,0,0,0,8,7,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step102243 : Forces 13 101 11 [1,2,10,0,0,8,7,0,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step168364 : Forces 13 101 12 [1,2,0,10,0,8,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step168365 : Forces 13 101 12 [1,2,11,10,0,8,7,0,6,0,4,5] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e21061e3148)] ?_
  decide +kernel

theorem step255665 : Forces 13 101 13 [1,2,0,10,11,8,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255666 : Forces 13 101 13 [1,2,12,10,11,8,7,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step255667 : Forces 13 101 13 [1,2,0,10,11,8,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step255668 : Forces 13 101 13 [1,2,0,10,11,8,7,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168366 : Forces 13 101 12 [1,2,0,10,11,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255667⟩, True.intro⟩, step255668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255669 : Forces 13 101 13 [1,2,0,10,0,8,7,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255670 : Forces 13 101 13 [1,2,12,10,0,8,7,11,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step350118 : Forces 13 101 14 [1,2,0,10,12,8,7,11,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350119 : Forces 13 101 14 [1,2,13,10,12,8,7,11,6,0,4,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step350120 : Forces 13 101 14 [1,2,0,10,12,8,7,11,6,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255671 : Forces 13 101 13 [1,2,0,10,12,8,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step350118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255672 : Forces 13 101 13 [1,2,0,10,0,8,7,11,6,12,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168367 : Forces 13 101 12 [1,2,0,10,0,8,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step255669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255670⟩, True.intro⟩, step255671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168368 : Forces 13 101 12 [1,2,0,10,0,8,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102244 : Forces 13 101 11 [1,2,0,10,0,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168365⟩, True.intro⟩, step168366⟩, True.intro⟩, True.intro⟩, step168367⟩, True.intro⟩, step168368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168369 : Forces 13 101 12 [1,2,0,0,10,8,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step255673 : Forces 13 101 13 [1,2,11,0,10,8,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step255674 : Forces 13 101 13 [1,2,11,12,10,8,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step255675 : Forces 13 101 13 [1,2,11,0,10,8,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255676 : Forces 13 101 13 [1,2,11,0,10,8,7,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step168370 : Forces 13 101 12 [1,2,11,0,10,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step255674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255675⟩, True.intro⟩, step255676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255677 : Forces 13 101 13 [1,2,0,11,10,8,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step255678 : Forces 13 101 13 [1,2,12,11,10,8,7,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step255679 : Forces 13 101 13 [1,2,0,11,10,8,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step255680 : Forces 13 101 13 [1,2,0,11,10,8,7,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step168371 : Forces 13 101 12 [1,2,0,11,10,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step255677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255679⟩, True.intro⟩, step255680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168372 : Forces 13 101 12 [1,2,0,0,10,8,7,11,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168373 : Forces 13 101 12 [1,2,0,0,10,8,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102245 : Forces 13 101 11 [1,2,0,0,10,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step168369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168370⟩, step168371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168372⟩, True.intro⟩, step168373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168374 : Forces 13 101 12 [1,2,0,0,0,8,7,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168375 : Forces 13 101 12 [1,2,11,0,0,8,7,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step255681 : Forces 13 101 13 [1,2,0,11,0,8,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255682 : Forces 13 101 13 [1,2,12,11,0,8,7,10,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step255683 : Forces 13 101 13 [1,2,0,11,12,8,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255684 : Forces 13 101 13 [1,2,0,11,0,8,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168376 : Forces 13 101 12 [1,2,0,11,0,8,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255682⟩, True.intro⟩, step255683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255685 : Forces 13 101 13 [1,2,0,0,11,8,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step255686 : Forces 13 101 13 [1,2,12,0,11,8,7,10,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step255687 : Forces 13 101 13 [1,2,0,12,11,8,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step255688 : Forces 13 101 13 [1,2,0,0,11,8,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step168377 : Forces 13 101 12 [1,2,0,0,11,8,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step255685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255686⟩, step255687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168378 : Forces 13 101 12 [1,2,0,0,0,8,7,10,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step102246 : Forces 13 101 11 [1,2,0,0,0,8,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step168374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168375⟩, step168376⟩, step168377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102247 : Forces 13 101 11 [1,2,0,0,0,8,7,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step51372 : Forces 13 101 10 [1,2,0,0,0,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step102242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102243⟩, step102244⟩, step102245⟩, True.intro⟩, True.intro⟩, step102246⟩, True.intro⟩, step102247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22995 : Forces 13 101 9 [1,2,0,0,0,8,7,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51372
  decide +kernel

theorem step102248 : Forces 13 101 11 [1,2,0,0,0,0,7,8,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step102249 : Forces 13 101 11 [1,2,10,0,0,0,7,8,6,0,4,5] [] Required := by
  refine priced 9998 [(714,p 0x19314918a40b51c9a268a41852082902),(2143,p 0xa5287962108)] ?_
  decide +kernel

theorem step168379 : Forces 13 101 12 [1,2,0,10,0,0,7,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168380 : Forces 13 101 12 [1,2,11,10,0,0,7,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step168381 : Forces 13 101 12 [1,2,0,10,11,0,7,8,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step255689 : Forces 13 101 13 [1,2,0,10,0,11,7,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255690 : Forces 13 101 13 [1,2,12,10,0,11,7,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350121 : Forces 13 101 14 [1,2,0,10,12,11,7,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350122 : Forces 13 101 14 [1,2,13,10,12,11,7,8,6,0,4,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step350123 : Forces 13 101 14 [1,2,0,10,12,11,7,8,6,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step255691 : Forces 13 101 13 [1,2,0,10,12,11,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255692 : Forces 13 101 13 [1,2,0,10,0,11,7,8,6,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168382 : Forces 13 101 12 [1,2,0,10,0,11,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255690⟩, True.intro⟩, step255691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168383 : Forces 13 101 12 [1,2,0,10,0,0,7,8,6,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102250 : Forces 13 101 11 [1,2,0,10,0,0,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168380⟩, True.intro⟩, step168381⟩, step168382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102251 : Forces 13 101 11 [1,2,0,0,10,0,7,8,6,0,4,5] [] Required := by
  refine priced 9999 [(476,p 0x19314918a40b51c992628f2c518828c2),(476,p 0x19314918a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step168384 : Forces 13 101 12 [1,2,0,0,0,10,7,8,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step168385 : Forces 13 101 12 [1,2,11,0,0,10,7,8,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step255693 : Forces 13 101 13 [1,2,0,11,0,10,7,8,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step255694 : Forces 13 101 13 [1,2,12,11,0,10,7,8,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350124 : Forces 13 101 14 [1,2,0,11,12,10,7,8,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350125 : Forces 13 101 14 [1,2,13,11,12,10,7,8,6,0,4,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step350126 : Forces 13 101 14 [1,2,0,11,12,10,7,8,6,13,4,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step255695 : Forces 13 101 13 [1,2,0,11,12,10,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step350124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step255696 : Forces 13 101 13 [1,2,0,11,0,10,7,8,6,12,4,5] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step168386 : Forces 13 101 12 [1,2,0,11,0,10,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step255693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step255694⟩, True.intro⟩, step255695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step255696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168387 : Forces 13 101 12 [1,2,0,0,11,10,7,8,6,0,4,5] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step168388 : Forces 13 101 12 [1,2,0,0,0,10,7,8,6,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102252 : Forces 13 101 11 [1,2,0,0,0,10,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step168384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168385⟩, step168386⟩, step168387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102253 : Forces 13 101 11 [1,2,0,0,0,0,7,8,6,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step51373 : Forces 13 101 10 [1,2,0,0,0,0,7,8,6,0,4,5] [] Required := by
  refine splitGap ?_ step102248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102249⟩, step102250⟩, step102251⟩, step102252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22996 : Forces 13 101 9 [1,2,0,0,0,0,7,8,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51373
  decide +kernel

theorem step22997 : Forces 13 101 9 [1,2,0,0,0,0,7,0,6,8,4,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10666 : Forces 13 101 8 [1,2,0,0,0,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step22991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22992⟩, step22993⟩, step22994⟩, step22995⟩, True.intro⟩, step22996⟩, True.intro⟩, step22997⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
