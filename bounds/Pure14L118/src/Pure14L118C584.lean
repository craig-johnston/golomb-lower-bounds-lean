import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8904 : Forces 14 118 9 [1,0,5,0,3,0,7,0,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34060 : Forces 14 118 11 [1,8,5,0,3,0,7,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step34061 : Forces 14 118 11 [1,8,5,10,3,0,7,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step34062 : Forces 14 118 11 [1,8,5,0,3,10,7,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step65043 : Forces 14 118 12 [1,8,5,0,3,0,7,10,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65044 : Forces 14 118 12 [1,8,5,11,3,0,7,10,0,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65045 : Forces 14 118 12 [1,8,5,0,3,11,7,10,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111990 : Forces 14 118 13 [1,8,5,0,3,0,7,10,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111991 : Forces 14 118 13 [1,8,5,12,3,0,7,10,11,0,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step111992 : Forces 14 118 13 [1,8,5,0,3,12,7,10,11,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step177538 : Forces 14 118 16 [1,8,5,0,3,0,7,10,11,12,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177539 : Forces 14 118 16 [1,8,5,15,3,0,7,10,11,12,0,4,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step183198 : Forces 14 118 17 [1,8,5,0,3,15,7,10,11,12,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183199 : Forces 14 118 17 [1,8,5,16,3,15,7,10,11,12,0,4,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step183200 : Forces 14 118 17 [1,8,5,0,3,15,7,10,11,12,16,4,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step177540 : Forces 14 118 16 [1,8,5,0,3,15,7,10,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step183198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177541 : Forces 14 118 16 [1,8,5,0,3,0,7,10,11,12,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step167904 : Forces 14 118 15 [1,8,5,0,3,0,7,10,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step177538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177539⟩, True.intro⟩, step177540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149969 : Forces 14 118 14 [1,8,5,0,3,0,7,10,11,12,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167904
  decide +kernel

theorem step111993 : Forces 14 118 13 [1,8,5,0,3,0,7,10,11,12,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149969
  decide +kernel

theorem step111994 : Forces 14 118 13 [1,8,5,0,3,0,7,10,11,0,12,4,2] [] Required := by
  refine priced 11 [(1,p 0x6cc524529044831468a41852082902),(2,p 0x52943463142108),(1,p 0x5294)] ?_
  decide +kernel

theorem step65046 : Forces 14 118 12 [1,8,5,0,3,0,7,10,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step111990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111991⟩, True.intro⟩, step111992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111993⟩, step111994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111995 : Forces 14 118 13 [1,8,5,0,3,0,7,10,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111996 : Forces 14 118 13 [1,8,5,12,3,0,7,10,0,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step111997 : Forces 14 118 13 [1,8,5,0,3,12,7,10,0,11,0,4,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a365250292712930949478e41862083102),(624,p 0x6cd5a8a94940949c68a41852082902),(3438,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177542 : Forces 14 118 16 [1,8,5,0,3,0,7,10,12,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177543 : Forces 14 118 16 [1,8,5,15,3,0,7,10,12,11,0,4,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step177544 : Forces 14 118 16 [1,8,5,0,3,15,7,10,12,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step183201 : Forces 14 118 17 [1,8,5,0,3,0,7,10,12,11,15,4,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183202 : Forces 14 118 17 [1,8,5,16,3,0,7,10,12,11,15,4,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step183203 : Forces 14 118 17 [1,8,5,0,3,16,7,10,12,11,15,4,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step177545 : Forces 14 118 16 [1,8,5,0,3,0,7,10,12,11,15,4,2] [] Required := by
  refine splitGap ?_ step183201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183202⟩, True.intro⟩, step183203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167905 : Forces 14 118 15 [1,8,5,0,3,0,7,10,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step177542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177543⟩, True.intro⟩, step177544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149970 : Forces 14 118 14 [1,8,5,0,3,0,7,10,12,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167905
  decide +kernel

theorem step111998 : Forces 14 118 13 [1,8,5,0,3,0,7,10,12,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149970
  decide +kernel

theorem step111999 : Forces 14 118 13 [1,8,5,0,3,0,7,10,0,11,12,4,2] [] Required := by
  refine priced 4 [(1,p 0xa92940f1cc5162906)] ?_
  decide +kernel

theorem step65047 : Forces 14 118 12 [1,8,5,0,3,0,7,10,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step111995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111996⟩, True.intro⟩, step111997⟩, True.intro⟩, True.intro⟩, step111998⟩, True.intro⟩, step111999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65048 : Forces 14 118 12 [1,8,5,0,3,0,7,10,0,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step34063 : Forces 14 118 11 [1,8,5,0,3,0,7,10,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65044⟩, True.intro⟩, step65045⟩, True.intro⟩, True.intro⟩, step65046⟩, step65047⟩, step65048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65049 : Forces 14 118 12 [1,8,5,0,3,0,7,0,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step65050 : Forces 14 118 12 [1,8,5,11,3,0,7,0,10,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65051 : Forces 14 118 12 [1,8,5,0,3,11,7,0,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112000 : Forces 14 118 13 [1,8,5,0,3,0,7,11,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step112001 : Forces 14 118 13 [1,8,5,12,3,0,7,11,10,0,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step112002 : Forces 14 118 13 [1,8,5,0,3,12,7,11,10,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step177546 : Forces 14 118 16 [1,8,5,0,3,0,7,11,10,12,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177547 : Forces 14 118 16 [1,8,5,15,3,0,7,11,10,12,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step177548 : Forces 14 118 16 [1,8,5,0,3,15,7,11,10,12,0,4,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step177549 : Forces 14 118 16 [1,8,5,0,3,0,7,11,10,12,15,4,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step167906 : Forces 14 118 15 [1,8,5,0,3,0,7,11,10,12,0,4,2] [] Required := by
  refine splitGap ?_ step177546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177547⟩, True.intro⟩, step177548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149971 : Forces 14 118 14 [1,8,5,0,3,0,7,11,10,12,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167906
  decide +kernel

theorem step112003 : Forces 14 118 13 [1,8,5,0,3,0,7,11,10,12,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149971
  decide +kernel

theorem step112004 : Forces 14 118 13 [1,8,5,0,3,0,7,11,10,0,12,4,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65052 : Forces 14 118 12 [1,8,5,0,3,0,7,11,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step112000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112001⟩, True.intro⟩, step112002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112003⟩, step112004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112005 : Forces 14 118 13 [1,8,5,0,3,0,7,0,10,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step112006 : Forces 14 118 13 [1,8,5,12,3,0,7,0,10,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step112007 : Forces 14 118 13 [1,8,5,0,3,12,7,0,10,11,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830941478c41852082902),(1,p 0xb5ac4210),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step177550 : Forces 14 118 16 [1,8,5,0,3,0,7,12,10,11,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177551 : Forces 14 118 16 [1,8,5,15,3,0,7,12,10,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step177552 : Forces 14 118 16 [1,8,5,0,3,15,7,12,10,11,0,4,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step177553 : Forces 14 118 16 [1,8,5,0,3,0,7,12,10,11,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step167907 : Forces 14 118 15 [1,8,5,0,3,0,7,12,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step177550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177551⟩, True.intro⟩, step177552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149972 : Forces 14 118 14 [1,8,5,0,3,0,7,12,10,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167907
  decide +kernel

theorem step112008 : Forces 14 118 13 [1,8,5,0,3,0,7,12,10,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149972
  decide +kernel

theorem step112009 : Forces 14 118 13 [1,8,5,0,3,0,7,0,10,11,12,4,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step65053 : Forces 14 118 12 [1,8,5,0,3,0,7,0,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step112005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112006⟩, True.intro⟩, step112007⟩, True.intro⟩, step112008⟩, True.intro⟩, True.intro⟩, step112009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65054 : Forces 14 118 12 [1,8,5,0,3,0,7,0,10,0,11,4,2] [] Required := by
  refine priced 9998 [(769,p 0x1b31492a4a0e44831468a41852082902),(769,p 0x5ca524992838f1cc5162906),(1539,p 0x14a508420318c)] ?_
  decide +kernel

theorem step34064 : Forces 14 118 11 [1,8,5,0,3,0,7,0,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step65049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65050⟩, True.intro⟩, step65051⟩, True.intro⟩, step65052⟩, True.intro⟩, step65053⟩, step65054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65055 : Forces 14 118 12 [1,8,5,0,3,0,7,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65056 : Forces 14 118 12 [1,8,5,11,3,0,7,0,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step65057 : Forces 14 118 12 [1,8,5,0,3,11,7,0,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step112010 : Forces 14 118 13 [1,8,5,0,3,0,7,11,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112011 : Forces 14 118 13 [1,8,5,12,3,0,7,11,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step112012 : Forces 14 118 13 [1,8,5,0,3,12,7,11,0,10,0,4,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a365250292712930949478e41862083102),(624,p 0x6cd5a8a94940949c68a41852082902),(3438,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177554 : Forces 14 118 16 [1,8,5,0,3,0,7,11,12,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177555 : Forces 14 118 16 [1,8,5,15,3,0,7,11,12,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step177556 : Forces 14 118 16 [1,8,5,0,3,15,7,11,12,10,0,4,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step177557 : Forces 14 118 16 [1,8,5,0,3,0,7,11,12,10,15,4,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step167908 : Forces 14 118 15 [1,8,5,0,3,0,7,11,12,10,0,4,2] [] Required := by
  refine splitGap ?_ step177554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177555⟩, True.intro⟩, step177556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149973 : Forces 14 118 14 [1,8,5,0,3,0,7,11,12,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167908
  decide +kernel

theorem step112013 : Forces 14 118 13 [1,8,5,0,3,0,7,11,12,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149973
  decide +kernel

theorem step112014 : Forces 14 118 13 [1,8,5,0,3,0,7,11,0,10,12,4,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65058 : Forces 14 118 12 [1,8,5,0,3,0,7,11,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112011⟩, True.intro⟩, step112012⟩, True.intro⟩, True.intro⟩, step112013⟩, True.intro⟩, step112014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112015 : Forces 14 118 13 [1,8,5,0,3,0,7,0,11,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step112016 : Forces 14 118 13 [1,8,5,12,3,0,7,0,11,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step112017 : Forces 14 118 13 [1,8,5,0,3,12,7,0,11,10,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290712830941478c41852082902),(1,p 0xb5ac4210),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step177558 : Forces 14 118 16 [1,8,5,0,3,0,7,12,11,10,0,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177559 : Forces 14 118 16 [1,8,5,15,3,0,7,12,11,10,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step183204 : Forces 14 118 17 [1,8,5,0,3,15,7,12,11,10,0,4,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183205 : Forces 14 118 17 [1,8,5,16,3,15,7,12,11,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step183206 : Forces 14 118 17 [1,8,5,0,3,15,7,12,11,10,16,4,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step177560 : Forces 14 118 16 [1,8,5,0,3,15,7,12,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step183204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177561 : Forces 14 118 16 [1,8,5,0,3,0,7,12,11,10,15,4,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step167909 : Forces 14 118 15 [1,8,5,0,3,0,7,12,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step177558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177559⟩, True.intro⟩, step177560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149974 : Forces 14 118 14 [1,8,5,0,3,0,7,12,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step167909
  decide +kernel

theorem step112018 : Forces 14 118 13 [1,8,5,0,3,0,7,12,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step149974
  decide +kernel

theorem step112019 : Forces 14 118 13 [1,8,5,0,3,0,7,0,11,10,12,4,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step65059 : Forces 14 118 12 [1,8,5,0,3,0,7,0,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step112015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112016⟩, True.intro⟩, step112017⟩, True.intro⟩, step112018⟩, True.intro⟩, True.intro⟩, step112019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65060 : Forces 14 118 12 [1,8,5,0,3,0,7,0,0,10,11,4,2] [] Required := by
  refine priced 9998 [(351,p 0xdae520e44831478a41852082902),(175,p 0xdae520e44831468a41852082902),(351,p 0xbaa4a0e44831468a41852082902),(877,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step34065 : Forces 14 118 11 [1,8,5,0,3,0,7,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65056⟩, True.intro⟩, step65057⟩, True.intro⟩, step65058⟩, step65059⟩, True.intro⟩, step65060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34066 : Forces 14 118 11 [1,8,5,0,3,0,7,0,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step18079 : Forces 14 118 10 [1,8,5,0,3,0,7,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34061⟩, True.intro⟩, step34062⟩, True.intro⟩, step34063⟩, step34064⟩, step34065⟩, step34066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8905 : Forces 14 118 9 [1,8,5,0,3,0,7,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18079
  decide +kernel

theorem step8906 : Forces 14 118 9 [1,0,5,8,3,0,7,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8907 : Forces 14 118 9 [1,0,5,0,3,8,7,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xdb6daa520e250612828f1c83162882),(834,p 0x6d54d121070e1882)] ?_
  decide +kernel

theorem step18080 : Forces 14 118 10 [1,0,5,0,3,0,7,8,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18081 : Forces 14 118 10 [1,9,5,0,3,0,7,8,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step18082 : Forces 14 118 10 [1,0,5,9,3,0,7,8,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18083 : Forces 14 118 10 [1,0,5,0,3,9,7,8,0,0,0,4,2] [] Required := by
  refine priced 9998 [(61,p 0x6db6cd4a0524e252612928f1883162882),(484,p 0x6db6cb4a0524e252612928f1883162882),(364,p 0x1b6d7292812938d1483162882),(303,p 0x36caa4a5014840e1882),(121,p 0x36aa64a5010840e1882),(515,p 0xa1082)] ?_
  decide +kernel

theorem step18084 : Forces 14 118 10 [1,0,5,0,3,0,7,8,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step18085 : Forces 14 118 10 [1,0,5,0,3,0,7,8,0,9,0,4,2] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c990628f1883162882),(193,p 0x6cd5a8a94940949c890628b14830e1882),(192,p 0x366ad45494a0890628b14830e1882)] ?_
  decide +kernel

theorem step18086 : Forces 14 118 10 [1,0,5,0,3,0,7,8,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step8908 : Forces 14 118 9 [1,0,5,0,3,0,7,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18081⟩, True.intro⟩, step18082⟩, True.intro⟩, step18083⟩, True.intro⟩, True.intro⟩, step18084⟩, step18085⟩, step18086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8909 : Forces 14 118 9 [1,0,5,0,3,0,7,0,8,0,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0xdb66a925ca41c992628f1883162882),(666,p 0xdb252924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step18087 : Forces 14 118 10 [1,0,5,0,3,0,7,0,0,8,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65061 : Forces 14 118 12 [1,9,5,0,3,0,7,0,0,8,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step65062 : Forces 14 118 12 [1,9,5,11,3,0,7,0,0,8,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step65063 : Forces 14 118 12 [1,9,5,0,3,11,7,0,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step112020 : Forces 14 118 13 [1,9,5,0,3,0,7,11,0,8,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step112021 : Forces 14 118 13 [1,9,5,12,3,0,7,11,0,8,0,4,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step112022 : Forces 14 118 13 [1,9,5,0,3,12,7,11,0,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112023 : Forces 14 118 13 [1,9,5,0,3,0,7,11,12,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931468c41852082902)] ?_
  decide +kernel

theorem step112024 : Forces 14 118 13 [1,9,5,0,3,0,7,11,0,8,12,4,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step65064 : Forces 14 118 12 [1,9,5,0,3,0,7,11,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step112020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112021⟩, True.intro⟩, step112022⟩, True.intro⟩, True.intro⟩, step112023⟩, True.intro⟩, step112024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65065 : Forces 14 118 12 [1,9,5,0,3,0,7,0,11,8,0,4,2] [] Required := by
  refine priced 10000 [(303,p 0x366ad435692e520e4c931478c41852082902),(152,p 0x366ad435692e520e4c831478c41852082902),(151,p 0x366ad435692e520e4c831478a41852082902),(152,p 0x366ad435692a520e4c831478a41852082902),(151,p 0x366ad435692a520e4c831468a41852082902),(303,p 0x1b2d6a26420e3c73142908)] ?_
  decide +kernel

theorem step65066 : Forces 14 118 12 [1,9,5,0,3,0,7,0,0,8,11,4,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step34067 : Forces 14 118 11 [1,9,5,0,3,0,7,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step65061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65062⟩, True.intro⟩, step65063⟩, True.intro⟩, step65064⟩, step65065⟩, True.intro⟩, step65066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18088 : Forces 14 118 10 [1,9,5,0,3,0,7,0,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34067
  decide +kernel

theorem step18089 : Forces 14 118 10 [1,0,5,9,3,0,7,0,0,8,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18090 : Forces 14 118 10 [1,0,5,0,3,9,7,0,0,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e290612828f1c831a3082),(1,p 0x366ad4553210710830910830e1882)] ?_
  decide +kernel

theorem step18091 : Forces 14 118 10 [1,0,5,0,3,0,7,9,0,8,0,4,2] [] Required := by
  refine priced 10000 [(769,p 0x6cd5a8d96940a49c990628f1883162882),(193,p 0x6cd5a8a94940949c890628b14830e1882),(192,p 0x366ad45494a0890628b14830e1882)] ?_
  decide +kernel

theorem step18092 : Forces 14 118 10 [1,0,5,0,3,0,7,0,9,8,0,4,2] [] Required := by
  refine priced 10000 [(229,p 0x6cd5a86ad25ca41ca92628f1883162882),(505,p 0x6cd5a86ad254a41c990628f1883162882),(321,p 0x6cd5a86ad254a41c890628b1483122082),(69,p 0x6cb5a8890838f1cc50e1882)] ?_
  decide +kernel

theorem step18093 : Forces 14 118 10 [1,0,5,0,3,0,7,0,0,8,9,4,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step8910 : Forces 14 118 9 [1,0,5,0,3,0,7,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step18087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18088⟩, True.intro⟩, step18089⟩, True.intro⟩, step18090⟩, True.intro⟩, step18091⟩, step18092⟩, True.intro⟩, step18093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8911 : Forces 14 118 9 [1,0,5,0,3,0,7,0,0,0,8,4,2] [] Required := by
  refine priced 10003 [(417,p 0x6db5ca41c990628f1883162882),(833,p 0x6d54c941c78e628b14830e1882),(417,p 0x5d34c841c78c628b14830e1882),(416,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step3719 : Forces 14 118 8 [1,0,5,0,3,0,7,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8905⟩, True.intro⟩, step8906⟩, True.intro⟩, step8907⟩, True.intro⟩, step8908⟩, step8909⟩, step8910⟩, step8911⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
