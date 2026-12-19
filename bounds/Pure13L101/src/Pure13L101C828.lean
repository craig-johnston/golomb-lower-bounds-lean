import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step124770 : Forces 13 101 11 [1,3,0,0,5,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198673 : Forces 13 101 12 [1,3,10,0,5,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step198674 : Forces 13 101 12 [1,3,10,11,5,0,8,0,6,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step288544 : Forces 13 101 13 [1,3,10,0,5,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step288545 : Forces 13 101 13 [1,3,10,12,5,11,8,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step436266 : Forces 13 101 16 [1,3,10,0,5,11,8,12,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436267 : Forces 13 101 16 [1,3,10,15,5,11,8,12,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step436268 : Forces 13 101 16 [1,3,10,0,5,11,8,12,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step413800 : Forces 13 101 15 [1,3,10,0,5,11,8,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step436266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368248 : Forces 13 101 14 [1,3,10,0,5,11,8,12,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step413800
  decide +kernel

theorem step288546 : Forces 13 101 13 [1,3,10,0,5,11,8,12,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step368248
  decide +kernel

theorem step288547 : Forces 13 101 13 [1,3,10,0,5,11,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step198675 : Forces 13 101 12 [1,3,10,0,5,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288546⟩, True.intro⟩, step288547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288548 : Forces 13 101 13 [1,3,10,0,5,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step288549 : Forces 13 101 13 [1,3,10,12,5,0,8,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288550 : Forces 13 101 13 [1,3,10,0,5,12,8,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step288551 : Forces 13 101 13 [1,3,10,0,5,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198676 : Forces 13 101 12 [1,3,10,0,5,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288549⟩, True.intro⟩, step288550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288552 : Forces 13 101 13 [1,3,10,0,5,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288553 : Forces 13 101 13 [1,3,10,12,5,0,8,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step288554 : Forces 13 101 13 [1,3,10,0,5,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288555 : Forces 13 101 13 [1,3,10,0,5,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step198677 : Forces 13 101 12 [1,3,10,0,5,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step288552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288553⟩, True.intro⟩, step288554⟩, True.intro⟩, step288555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124771 : Forces 13 101 11 [1,3,10,0,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step198674⟩, True.intro⟩, step198675⟩, True.intro⟩, step198676⟩, True.intro⟩, step198677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198678 : Forces 13 101 12 [1,3,0,10,5,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198679 : Forces 13 101 12 [1,3,11,10,5,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step288556 : Forces 13 101 13 [1,3,0,10,5,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288557 : Forces 13 101 13 [1,3,12,10,5,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288558 : Forces 13 101 13 [1,3,0,10,5,11,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step288559 : Forces 13 101 13 [1,3,0,10,5,11,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step198680 : Forces 13 101 12 [1,3,0,10,5,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288558⟩, True.intro⟩, step288559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288560 : Forces 13 101 13 [1,3,0,10,5,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288561 : Forces 13 101 13 [1,3,12,10,5,0,8,11,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step288562 : Forces 13 101 13 [1,3,0,10,5,12,8,11,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step288563 : Forces 13 101 13 [1,3,0,10,5,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198681 : Forces 13 101 12 [1,3,0,10,5,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288561⟩, True.intro⟩, True.intro⟩, step288562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288564 : Forces 13 101 13 [1,3,0,10,5,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288565 : Forces 13 101 13 [1,3,12,10,5,0,8,0,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step288566 : Forces 13 101 13 [1,3,0,10,5,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step288567 : Forces 13 101 13 [1,3,0,10,5,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step198682 : Forces 13 101 12 [1,3,0,10,5,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step288564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288565⟩, True.intro⟩, True.intro⟩, step288566⟩, True.intro⟩, step288567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124772 : Forces 13 101 11 [1,3,0,10,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198679⟩, True.intro⟩, True.intro⟩, step198680⟩, True.intro⟩, step198681⟩, True.intro⟩, step198682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198683 : Forces 13 101 12 [1,3,0,0,5,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step198684 : Forces 13 101 12 [1,3,11,0,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step288568 : Forces 13 101 13 [1,3,0,11,5,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step288569 : Forces 13 101 13 [1,3,12,11,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step288570 : Forces 13 101 13 [1,3,0,11,5,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step288571 : Forces 13 101 13 [1,3,0,11,5,10,8,0,6,12,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step198685 : Forces 13 101 12 [1,3,0,11,5,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step288568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288570⟩, True.intro⟩, step288571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288572 : Forces 13 101 13 [1,3,0,0,5,10,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288573 : Forces 13 101 13 [1,3,12,0,5,10,8,11,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288574 : Forces 13 101 13 [1,3,0,12,5,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step288575 : Forces 13 101 13 [1,3,0,0,5,10,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198686 : Forces 13 101 12 [1,3,0,0,5,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step288572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288573⟩, step288574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198687 : Forces 13 101 12 [1,3,0,0,5,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step124773 : Forces 13 101 11 [1,3,0,0,5,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step198683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198684⟩, step198685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198686⟩, True.intro⟩, step198687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198688 : Forces 13 101 12 [1,3,0,0,5,0,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step288576 : Forces 13 101 13 [1,3,11,0,5,0,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step368249 : Forces 13 101 14 [1,3,11,12,5,0,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step368250 : Forces 13 101 14 [1,3,11,12,5,13,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step368251 : Forces 13 101 14 [1,3,11,12,5,0,8,10,6,13,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step288577 : Forces 13 101 13 [1,3,11,12,5,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step368249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368252 : Forces 13 101 14 [1,3,11,0,5,12,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step368253 : Forces 13 101 14 [1,3,11,13,5,12,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step368254 : Forces 13 101 14 [1,3,11,0,5,12,8,10,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step288578 : Forces 13 101 13 [1,3,11,0,5,12,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step368252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288579 : Forces 13 101 13 [1,3,11,0,5,0,8,10,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198689 : Forces 13 101 12 [1,3,11,0,5,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step288576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288577⟩, True.intro⟩, step288578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198690 : Forces 13 101 12 [1,3,0,11,5,0,8,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step198691 : Forces 13 101 12 [1,3,0,0,5,11,8,10,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step198692 : Forces 13 101 12 [1,3,0,0,5,0,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step124774 : Forces 13 101 11 [1,3,0,0,5,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step198688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198689⟩, step198690⟩, True.intro⟩, step198691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198693 : Forces 13 101 12 [1,3,0,0,5,0,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step288580 : Forces 13 101 13 [1,3,11,0,5,0,8,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288581 : Forces 13 101 13 [1,3,11,12,5,0,8,0,6,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step288582 : Forces 13 101 13 [1,3,11,0,5,12,8,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step288583 : Forces 13 101 13 [1,3,11,0,5,0,8,12,6,10,7,2] [] Required := by
  refine priced 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] ?_
  decide +kernel

theorem step198694 : Forces 13 101 12 [1,3,11,0,5,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step288580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288581⟩, True.intro⟩, step288582⟩, True.intro⟩, step288583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198695 : Forces 13 101 12 [1,3,0,11,5,0,8,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198696 : Forces 13 101 12 [1,3,0,0,5,11,8,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step198697 : Forces 13 101 12 [1,3,0,0,5,0,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step124775 : Forces 13 101 11 [1,3,0,0,5,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step198693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198694⟩, step198695⟩, True.intro⟩, step198696⟩, True.intro⟩, step198697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68354 : Forces 13 101 10 [1,3,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step124770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124771⟩, step124772⟩, True.intro⟩, step124773⟩, True.intro⟩, step124774⟩, True.intro⟩, step124775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32125 : Forces 13 101 9 [1,3,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68354
  decide +kernel

theorem step124776 : Forces 13 101 11 [1,3,0,0,5,0,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step124777 : Forces 13 101 11 [1,3,10,0,5,0,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step198698 : Forces 13 101 12 [1,3,0,10,5,0,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step198699 : Forces 13 101 12 [1,3,11,10,5,0,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step288584 : Forces 13 101 13 [1,3,0,10,5,11,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288585 : Forces 13 101 13 [1,3,12,10,5,11,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step288586 : Forces 13 101 13 [1,3,0,10,5,11,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step288587 : Forces 13 101 13 [1,3,0,10,5,11,0,8,6,12,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step198700 : Forces 13 101 12 [1,3,0,10,5,11,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step288584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288586⟩, True.intro⟩, True.intro⟩, step288587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288588 : Forces 13 101 13 [1,3,0,10,5,0,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288589 : Forces 13 101 13 [1,3,12,10,5,0,11,8,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step368255 : Forces 13 101 14 [1,3,0,10,5,12,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368256 : Forces 13 101 14 [1,3,13,10,5,12,11,8,6,0,7,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step368257 : Forces 13 101 14 [1,3,0,10,5,12,11,8,6,13,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step288590 : Forces 13 101 13 [1,3,0,10,5,12,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step368255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288591 : Forces 13 101 13 [1,3,0,10,5,0,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step198701 : Forces 13 101 12 [1,3,0,10,5,0,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step288588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288589⟩, True.intro⟩, True.intro⟩, step288590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288592 : Forces 13 101 13 [1,3,0,10,5,0,0,8,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step288593 : Forces 13 101 13 [1,3,12,10,5,0,0,8,6,11,7,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step288594 : Forces 13 101 13 [1,3,0,10,5,12,0,8,6,11,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step288595 : Forces 13 101 13 [1,3,0,10,5,0,12,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step198702 : Forces 13 101 12 [1,3,0,10,5,0,0,8,6,11,7,2] [] Required := by
  refine splitGap ?_ step288592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288593⟩, True.intro⟩, True.intro⟩, step288594⟩, step288595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124778 : Forces 13 101 11 [1,3,0,10,5,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step198698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198699⟩, True.intro⟩, True.intro⟩, step198700⟩, step198701⟩, True.intro⟩, True.intro⟩, step198702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198703 : Forces 13 101 12 [1,3,0,0,5,10,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step198704 : Forces 13 101 12 [1,3,11,0,5,10,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step288596 : Forces 13 101 13 [1,3,0,11,5,10,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step288597 : Forces 13 101 13 [1,3,12,11,5,10,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288598 : Forces 13 101 13 [1,3,0,11,5,10,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step288599 : Forces 13 101 13 [1,3,0,11,5,10,0,8,6,12,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step198705 : Forces 13 101 12 [1,3,0,11,5,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step288596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288598⟩, True.intro⟩, True.intro⟩, step288599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288600 : Forces 13 101 13 [1,3,0,0,5,10,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288601 : Forces 13 101 13 [1,3,12,0,5,10,11,8,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step368258 : Forces 13 101 14 [1,3,0,12,5,10,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368259 : Forces 13 101 14 [1,3,13,12,5,10,11,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step368260 : Forces 13 101 14 [1,3,0,12,5,10,11,8,6,13,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step288602 : Forces 13 101 13 [1,3,0,12,5,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step368258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288603 : Forces 13 101 13 [1,3,0,0,5,10,11,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198706 : Forces 13 101 12 [1,3,0,0,5,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step288600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288601⟩, step288602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288604 : Forces 13 101 13 [1,3,0,0,5,10,0,8,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step288605 : Forces 13 101 13 [1,3,12,0,5,10,0,8,6,11,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step288606 : Forces 13 101 13 [1,3,0,12,5,10,0,8,6,11,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step288607 : Forces 13 101 13 [1,3,0,0,5,10,12,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step198707 : Forces 13 101 12 [1,3,0,0,5,10,0,8,6,11,7,2] [] Required := by
  refine splitGap ?_ step288604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288605⟩, step288606⟩, True.intro⟩, True.intro⟩, step288607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124779 : Forces 13 101 11 [1,3,0,0,5,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step198703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198704⟩, step198705⟩, True.intro⟩, True.intro⟩, step198706⟩, True.intro⟩, True.intro⟩, step198707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198708 : Forces 13 101 12 [1,3,0,0,5,0,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step198709 : Forces 13 101 12 [1,3,11,0,5,0,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step288608 : Forces 13 101 13 [1,3,0,11,5,0,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step288609 : Forces 13 101 13 [1,3,12,11,5,0,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step368261 : Forces 13 101 14 [1,3,0,11,5,12,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368262 : Forces 13 101 14 [1,3,13,11,5,12,10,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step368263 : Forces 13 101 14 [1,3,0,11,5,12,10,8,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step288610 : Forces 13 101 13 [1,3,0,11,5,12,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step368261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288611 : Forces 13 101 13 [1,3,0,11,5,0,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step198710 : Forces 13 101 12 [1,3,0,11,5,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step288608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288609⟩, True.intro⟩, True.intro⟩, step288610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288612 : Forces 13 101 13 [1,3,0,0,5,11,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step288613 : Forces 13 101 13 [1,3,12,0,5,11,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step368264 : Forces 13 101 14 [1,3,0,12,5,11,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step368265 : Forces 13 101 14 [1,3,13,12,5,11,10,8,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step368266 : Forces 13 101 14 [1,3,0,12,5,11,10,8,6,13,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step288614 : Forces 13 101 13 [1,3,0,12,5,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step368264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288615 : Forces 13 101 13 [1,3,0,0,5,11,10,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step198711 : Forces 13 101 12 [1,3,0,0,5,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step288612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288613⟩, step288614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198712 : Forces 13 101 12 [1,3,0,0,5,0,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step124780 : Forces 13 101 11 [1,3,0,0,5,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step198708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198709⟩, step198710⟩, True.intro⟩, step198711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198713 : Forces 13 101 12 [1,3,0,0,5,0,0,8,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step198714 : Forces 13 101 12 [1,3,11,0,5,0,0,8,6,10,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step198715 : Forces 13 101 12 [1,3,0,11,5,0,0,8,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step198716 : Forces 13 101 12 [1,3,0,0,5,11,0,8,6,10,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step198717 : Forces 13 101 12 [1,3,0,0,5,0,11,8,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step124781 : Forces 13 101 11 [1,3,0,0,5,0,0,8,6,10,7,2] [] Required := by
  refine splitGap ?_ step198713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198714⟩, step198715⟩, True.intro⟩, step198716⟩, step198717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68355 : Forces 13 101 10 [1,3,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step124776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124777⟩, step124778⟩, True.intro⟩, step124779⟩, step124780⟩, True.intro⟩, True.intro⟩, step124781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32126 : Forces 13 101 9 [1,3,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step68355
  decide +kernel

theorem step124782 : Forces 13 101 11 [1,3,0,0,5,0,0,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step124783 : Forces 13 101 11 [1,3,10,0,5,0,0,0,6,8,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step124784 : Forces 13 101 11 [1,3,0,10,5,0,0,0,6,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step124785 : Forces 13 101 11 [1,3,0,0,5,10,0,0,6,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step198718 : Forces 13 101 12 [1,3,0,0,5,0,10,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step198719 : Forces 13 101 12 [1,3,11,0,5,0,10,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step288616 : Forces 13 101 13 [1,3,0,11,5,0,10,0,6,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288617 : Forces 13 101 13 [1,3,12,11,5,0,10,0,6,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288618 : Forces 13 101 13 [1,3,0,11,5,12,10,0,6,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step288619 : Forces 13 101 13 [1,3,0,11,5,0,10,12,6,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step198720 : Forces 13 101 12 [1,3,0,11,5,0,10,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step288616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288617⟩, True.intro⟩, True.intro⟩, step288618⟩, True.intro⟩, step288619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198721 : Forces 13 101 12 [1,3,0,0,5,11,10,0,6,8,7,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step198722 : Forces 13 101 12 [1,3,0,0,5,0,10,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step124786 : Forces 13 101 11 [1,3,0,0,5,0,10,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step198718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198719⟩, step198720⟩, True.intro⟩, step198721⟩, True.intro⟩, step198722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124787 : Forces 13 101 11 [1,3,0,0,5,0,0,10,6,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step68356 : Forces 13 101 10 [1,3,0,0,5,0,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step124782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124783⟩, step124784⟩, True.intro⟩, step124785⟩, step124786⟩, step124787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32127 : Forces 13 101 9 [1,3,0,0,5,0,0,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step68356
  decide +kernel

theorem step14427 : Forces 13 101 8 [1,3,0,0,5,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step32128 : Forces 13 101 9 [1,3,7,0,5,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831478a41852082902),(1,p 0xc98b5194d344731468841842082102),(1,p 0xc98b5134d13c63142908)] ?_
  decide +kernel

theorem step32129 : Forces 13 101 9 [1,3,7,8,5,0,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534c83143988),(1,p 0xc98b5194d34473143188),(1,p 0x64c5a89a689e318a)] ?_
  decide +kernel

theorem step32130 : Forces 13 101 9 [1,3,7,0,5,8,0,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa990730839468c41852082902),(1,p 0xc5ac9a239ce),(2,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step68357 : Forces 13 101 10 [1,3,7,0,5,0,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step68358 : Forces 13 101 10 [1,3,7,9,5,0,8,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step288620 : Forces 13 101 13 [1,3,7,0,5,9,8,0,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step288621 : Forces 13 101 13 [1,3,7,12,5,9,8,0,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step368267 : Forces 13 101 14 [1,3,7,0,5,9,8,12,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368268 : Forces 13 101 14 [1,3,7,13,5,9,8,12,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step436269 : Forces 13 101 16 [1,3,7,0,5,9,8,12,13,6,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step436270 : Forces 13 101 16 [1,3,7,15,5,9,8,12,13,6,0,2] [] Required := by
  refine collision 0 5 7 10 31 ?_
  decide +kernel

theorem step436271 : Forces 13 101 16 [1,3,7,0,5,9,8,12,13,6,15,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step413801 : Forces 13 101 15 [1,3,7,0,5,9,8,12,13,6,0,2] [] Required := by
  refine splitGap ?_ step436269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436271⟩, True.intro⟩
  decide +kernel

theorem step368269 : Forces 13 101 14 [1,3,7,0,5,9,8,12,13,6,0,2] [] Required := by
  refine advance 4 6 ?_ step413801
  decide +kernel

theorem step368270 : Forces 13 101 14 [1,3,7,0,5,9,8,12,0,6,13,2] [] Required := by
  refine priced 2 [(1,p 0xa4a42908)] ?_
  decide +kernel

theorem step288622 : Forces 13 101 13 [1,3,7,0,5,9,8,12,0,6,0,2] [] Required := by
  refine splitGap ?_ step368267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368269⟩, True.intro⟩, step368270⟩, True.intro⟩
  decide +kernel

theorem step368271 : Forces 13 101 14 [1,3,7,0,5,9,8,0,12,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step368272 : Forces 13 101 14 [1,3,7,13,5,9,8,0,12,6,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step436272 : Forces 13 101 16 [1,3,7,0,5,9,8,13,12,6,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step436273 : Forces 13 101 16 [1,3,7,15,5,9,8,13,12,6,0,2] [] Required := by
  refine collision 0 5 7 10 31 ?_
  decide +kernel

theorem step436274 : Forces 13 101 16 [1,3,7,0,5,9,8,13,12,6,15,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step413802 : Forces 13 101 15 [1,3,7,0,5,9,8,13,12,6,0,2] [] Required := by
  refine splitGap ?_ step436272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436274⟩, True.intro⟩
  decide +kernel

theorem step368273 : Forces 13 101 14 [1,3,7,0,5,9,8,13,12,6,0,2] [] Required := by
  refine advance 4 6 ?_ step413802
  decide +kernel

theorem step368274 : Forces 13 101 14 [1,3,7,0,5,9,8,0,12,6,13,2] [] Required := by
  refine priced 5 [(1,p 0x132107162106),(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step288623 : Forces 13 101 13 [1,3,7,0,5,9,8,0,12,6,0,2] [] Required := by
  refine splitGap ?_ step368271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368273⟩, True.intro⟩, True.intro⟩, step368274⟩, True.intro⟩
  decide +kernel

theorem step288624 : Forces 13 101 13 [1,3,7,0,5,9,8,0,0,6,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step198723 : Forces 13 101 12 [1,3,7,0,5,9,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step288620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288622⟩, step288623⟩, True.intro⟩, step288624⟩, True.intro⟩
  decide +kernel

theorem step124788 : Forces 13 101 11 [1,3,7,0,5,9,8,0,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step198723
  decide +kernel

theorem step68359 : Forces 13 101 10 [1,3,7,0,5,9,8,0,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step124788
  decide +kernel

theorem step288625 : Forces 13 101 13 [1,3,7,0,5,0,8,9,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step288626 : Forces 13 101 13 [1,3,7,12,5,0,8,9,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288627 : Forces 13 101 13 [1,3,7,0,5,12,8,9,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step368275 : Forces 13 101 14 [1,3,7,0,5,0,8,9,12,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step368276 : Forces 13 101 14 [1,3,7,13,5,0,8,9,12,6,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step368277 : Forces 13 101 14 [1,3,7,0,5,13,8,9,12,6,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step368278 : Forces 13 101 14 [1,3,7,0,5,0,8,9,12,6,13,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step288628 : Forces 13 101 13 [1,3,7,0,5,0,8,9,12,6,0,2] [] Required := by
  refine splitGap ?_ step368275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368276⟩, True.intro⟩, step368277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368278⟩, True.intro⟩
  decide +kernel

theorem step368279 : Forces 13 101 14 [1,3,7,0,5,0,8,9,0,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step368280 : Forces 13 101 14 [1,3,7,13,5,0,8,9,0,6,12,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step368281 : Forces 13 101 14 [1,3,7,0,5,13,8,9,0,6,12,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step436275 : Forces 13 101 16 [1,3,7,0,5,0,8,9,13,6,12,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436276 : Forces 13 101 16 [1,3,7,15,5,0,8,9,13,6,12,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step436277 : Forces 13 101 16 [1,3,7,0,5,15,8,9,13,6,12,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step413803 : Forces 13 101 15 [1,3,7,0,5,0,8,9,13,6,12,2] [] Required := by
  refine splitGap ?_ step436275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436276⟩, True.intro⟩, step436277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368282 : Forces 13 101 14 [1,3,7,0,5,0,8,9,13,6,12,2] [] Required := by
  refine advance 10 12 ?_ step413803
  decide +kernel

theorem step288629 : Forces 13 101 13 [1,3,7,0,5,0,8,9,0,6,12,2] [] Required := by
  refine splitGap ?_ step368279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368280⟩, True.intro⟩, step368281⟩, True.intro⟩, True.intro⟩, step368282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198724 : Forces 13 101 12 [1,3,7,0,5,0,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step288625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288626⟩, True.intro⟩, step288627⟩, True.intro⟩, True.intro⟩, step288628⟩, True.intro⟩, step288629⟩, True.intro⟩
  decide +kernel

theorem step124789 : Forces 13 101 11 [1,3,7,0,5,0,8,9,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step198724
  decide +kernel

theorem step68360 : Forces 13 101 10 [1,3,7,0,5,0,8,9,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step124789
  decide +kernel

theorem step288630 : Forces 13 101 13 [1,3,7,0,5,0,8,0,9,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step288631 : Forces 13 101 13 [1,3,7,12,5,0,8,0,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step368283 : Forces 13 101 14 [1,3,7,0,5,12,8,0,9,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step368284 : Forces 13 101 14 [1,3,7,13,5,12,8,0,9,6,0,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step413804 : Forces 13 101 15 [1,3,7,0,5,12,8,13,9,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step413805 : Forces 13 101 15 [1,3,7,14,5,12,8,13,9,6,0,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step413806 : Forces 13 101 15 [1,3,7,0,5,12,8,13,9,6,14,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step368285 : Forces 13 101 14 [1,3,7,0,5,12,8,13,9,6,0,2] [] Required := by
  refine splitGap ?_ step413804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413806⟩, True.intro⟩
  decide +kernel

theorem step368286 : Forces 13 101 14 [1,3,7,0,5,12,8,0,9,6,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step288632 : Forces 13 101 13 [1,3,7,0,5,12,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step368283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368285⟩, True.intro⟩, True.intro⟩, step368286⟩, True.intro⟩
  decide +kernel

theorem step368287 : Forces 13 101 14 [1,3,7,0,5,0,8,12,9,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step368288 : Forces 13 101 14 [1,3,7,13,5,0,8,12,9,6,0,2] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step368289 : Forces 13 101 14 [1,3,7,0,5,13,8,12,9,6,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step368290 : Forces 13 101 14 [1,3,7,0,5,0,8,12,9,6,13,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step288633 : Forces 13 101 13 [1,3,7,0,5,0,8,12,9,6,0,2] [] Required := by
  refine splitGap ?_ step368287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368288⟩, True.intro⟩, step368289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368290⟩, True.intro⟩
  decide +kernel

theorem step288634 : Forces 13 101 13 [1,3,7,0,5,0,8,0,9,6,12,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e44731468a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step198725 : Forces 13 101 12 [1,3,7,0,5,0,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step288630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288631⟩, True.intro⟩, step288632⟩, True.intro⟩, step288633⟩, True.intro⟩, True.intro⟩, step288634⟩, True.intro⟩
  decide +kernel

theorem step124790 : Forces 13 101 11 [1,3,7,0,5,0,8,0,9,6,0,2] [] Required := by
  refine advance 0 3 ?_ step198725
  decide +kernel

theorem step68361 : Forces 13 101 10 [1,3,7,0,5,0,8,0,9,6,0,2] [] Required := by
  refine advance 1 3 ?_ step124790
  decide +kernel

theorem step68362 : Forces 13 101 10 [1,3,7,0,5,0,8,0,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32131 : Forces 13 101 9 [1,3,7,0,5,0,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68358⟩, True.intro⟩, step68359⟩, True.intro⟩, step68360⟩, step68361⟩, True.intro⟩, step68362⟩, True.intro⟩
  decide +kernel

theorem step68363 : Forces 13 101 10 [1,3,7,0,5,0,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step68364 : Forces 13 101 10 [1,3,7,9,5,0,0,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step288635 : Forces 13 101 13 [1,3,7,0,5,9,0,8,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step288636 : Forces 13 101 13 [1,3,7,12,5,9,0,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step368291 : Forces 13 101 14 [1,3,7,0,5,9,12,8,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step368292 : Forces 13 101 14 [1,3,7,13,5,9,12,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step368293 : Forces 13 101 14 [1,3,7,0,5,9,12,8,13,6,0,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step368294 : Forces 13 101 14 [1,3,7,0,5,9,12,8,0,6,13,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step288637 : Forces 13 101 13 [1,3,7,0,5,9,12,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step368291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368293⟩, True.intro⟩, step368294⟩, True.intro⟩
  decide +kernel

theorem step368295 : Forces 13 101 14 [1,3,7,0,5,9,0,8,12,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step368296 : Forces 13 101 14 [1,3,7,13,5,9,0,8,12,6,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step368297 : Forces 13 101 14 [1,3,7,0,5,9,13,8,12,6,0,2] [] Required := by
  refine priced 9998 [(833,p 0x19316a18b48c5a068c41862083102),(3334,p 0x5ad6)] ?_
  decide +kernel

theorem step368298 : Forces 13 101 14 [1,3,7,0,5,9,0,8,12,6,13,2] [] Required := by
  refine priced 9997 [(833,p 0xa92730839468c41862083102),(2500,p 0x39ce)] ?_
  decide +kernel

theorem step288638 : Forces 13 101 13 [1,3,7,0,5,9,0,8,12,6,0,2] [] Required := by
  refine splitGap ?_ step368295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368296⟩, True.intro⟩, True.intro⟩, step368297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368298⟩, True.intro⟩
  decide +kernel

theorem step288639 : Forces 13 101 13 [1,3,7,0,5,9,0,8,0,6,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step198726 : Forces 13 101 12 [1,3,7,0,5,9,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step288635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288636⟩, True.intro⟩, True.intro⟩, step288637⟩, True.intro⟩, step288638⟩, True.intro⟩, step288639⟩, True.intro⟩
  decide +kernel

theorem step124791 : Forces 13 101 11 [1,3,7,0,5,9,0,8,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step198726
  decide +kernel

theorem step68365 : Forces 13 101 10 [1,3,7,0,5,9,0,8,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step124791
  decide +kernel

theorem step288640 : Forces 13 101 13 [1,3,7,0,5,0,9,8,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step288641 : Forces 13 101 13 [1,3,7,12,5,0,9,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step288642 : Forces 13 101 13 [1,3,7,0,5,12,9,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step368299 : Forces 13 101 14 [1,3,7,0,5,0,9,8,12,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step368300 : Forces 13 101 14 [1,3,7,13,5,0,9,8,12,6,0,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step368301 : Forces 13 101 14 [1,3,7,0,5,13,9,8,12,6,0,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step413807 : Forces 13 101 15 [1,3,7,0,5,0,9,8,12,6,13,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step413808 : Forces 13 101 15 [1,3,7,14,5,0,9,8,12,6,13,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step413809 : Forces 13 101 15 [1,3,7,0,5,14,9,8,12,6,13,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step368302 : Forces 13 101 14 [1,3,7,0,5,0,9,8,12,6,13,2] [] Required := by
  refine splitGap ?_ step413807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413808⟩, True.intro⟩, step413809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288643 : Forces 13 101 13 [1,3,7,0,5,0,9,8,12,6,0,2] [] Required := by
  refine splitGap ?_ step368299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368300⟩, True.intro⟩, step368301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368302⟩, True.intro⟩
  decide +kernel

theorem step368303 : Forces 13 101 14 [1,3,7,0,5,0,9,8,0,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step368304 : Forces 13 101 14 [1,3,7,13,5,0,9,8,0,6,12,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step368305 : Forces 13 101 14 [1,3,7,0,5,13,9,8,0,6,12,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step436278 : Forces 13 101 16 [1,3,7,0,5,0,9,8,13,6,12,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436279 : Forces 13 101 16 [1,3,7,15,5,0,9,8,13,6,12,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step436280 : Forces 13 101 16 [1,3,7,0,5,15,9,8,13,6,12,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step413810 : Forces 13 101 15 [1,3,7,0,5,0,9,8,13,6,12,2] [] Required := by
  refine splitGap ?_ step436278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436279⟩, True.intro⟩, step436280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368306 : Forces 13 101 14 [1,3,7,0,5,0,9,8,13,6,12,2] [] Required := by
  refine advance 10 12 ?_ step413810
  decide +kernel

theorem step288644 : Forces 13 101 13 [1,3,7,0,5,0,9,8,0,6,12,2] [] Required := by
  refine splitGap ?_ step368303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step368304⟩, True.intro⟩, step368305⟩, True.intro⟩, True.intro⟩, step368306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198727 : Forces 13 101 12 [1,3,7,0,5,0,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step288640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288641⟩, True.intro⟩, step288642⟩, True.intro⟩, True.intro⟩, step288643⟩, True.intro⟩, step288644⟩, True.intro⟩
  decide +kernel

theorem step124792 : Forces 13 101 11 [1,3,7,0,5,0,9,8,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step198727
  decide +kernel

theorem step68366 : Forces 13 101 10 [1,3,7,0,5,0,9,8,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step124792
  decide +kernel

theorem step68367 : Forces 13 101 10 [1,3,7,0,5,0,0,8,9,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step68368 : Forces 13 101 10 [1,3,7,0,5,0,0,8,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32132 : Forces 13 101 9 [1,3,7,0,5,0,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step68363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68364⟩, True.intro⟩, step68365⟩, step68366⟩, True.intro⟩, step68367⟩, True.intro⟩, step68368⟩, True.intro⟩
  decide +kernel

theorem step32133 : Forces 13 101 9 [1,3,7,0,5,0,0,0,8,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d255544731468a41852082902),(1,p 0x316b2279a318a),(1,p 0xb5ac89e318c)] ?_
  decide +kernel

theorem step32134 : Forces 13 101 9 [1,3,7,0,5,0,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14428 : Forces 13 101 8 [1,3,7,0,5,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32129⟩, True.intro⟩, step32130⟩, step32131⟩, step32132⟩, step32133⟩, True.intro⟩, step32134⟩, True.intro⟩
  decide +kernel

end Pure13L101
