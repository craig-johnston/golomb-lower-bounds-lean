import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44234 : Forces 13 101 9 [2,1,0,0,0,0,7,0,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44235 : Forces 13 101 9 [2,1,8,0,0,0,7,0,6,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154776 : Forces 13 101 11 [2,1,0,8,0,0,7,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154777 : Forces 13 101 11 [2,1,10,8,0,0,7,0,6,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step236675 : Forces 13 101 12 [2,1,0,8,10,0,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236676 : Forces 13 101 12 [2,1,11,8,10,0,7,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step236677 : Forces 13 101 12 [2,1,0,8,10,11,7,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236678 : Forces 13 101 12 [2,1,0,8,10,0,7,11,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step236679 : Forces 13 101 12 [2,1,0,8,10,0,7,0,6,11,4,5] [] Required := by
  refine priced 33 [(1,p 0x325a0e4c831439882c518828c2),(3,p 0x2e4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step154778 : Forces 13 101 11 [2,1,0,8,10,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236676⟩, True.intro⟩, True.intro⟩, step236677⟩, True.intro⟩, step236678⟩, True.intro⟩, step236679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236680 : Forces 13 101 12 [2,1,0,8,0,10,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236681 : Forces 13 101 12 [2,1,11,8,0,10,7,0,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step332232 : Forces 13 101 13 [2,1,0,8,11,10,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332233 : Forces 13 101 13 [2,1,12,8,11,10,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step332234 : Forces 13 101 13 [2,1,0,8,11,10,7,12,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step332235 : Forces 13 101 13 [2,1,0,8,11,10,7,0,6,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236682 : Forces 13 101 12 [2,1,0,8,11,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332234⟩, True.intro⟩, step332235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236683 : Forces 13 101 12 [2,1,0,8,0,10,7,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236684 : Forces 13 101 12 [2,1,0,8,0,10,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step154779 : Forces 13 101 11 [2,1,0,8,0,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236681⟩, True.intro⟩, step236682⟩, True.intro⟩, True.intro⟩, step236683⟩, True.intro⟩, step236684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154780 : Forces 13 101 11 [2,1,0,8,0,0,7,10,6,0,4,5] [] Required := by
  refine priced 10000 [(152,p 0x19314918a40b51c9a239482c518828c2),(757,p 0x19314916a40a51c9a239482c518828c2),(303,p 0x64b52489a294824418820c2)] ?_
  decide +kernel

theorem step154781 : Forces 13 101 11 [2,1,0,8,0,0,7,0,6,10,4,5] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91248 : Forces 13 101 10 [2,1,0,8,0,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154777⟩, True.intro⟩, step154778⟩, step154779⟩, True.intro⟩, step154780⟩, True.intro⟩, step154781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44236 : Forces 13 101 9 [2,1,0,8,0,0,7,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91248
  decide +kernel

theorem step154782 : Forces 13 101 11 [2,1,0,0,8,0,7,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step332236 : Forces 13 101 13 [2,1,10,0,8,0,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step332237 : Forces 13 101 13 [2,1,10,12,8,0,7,0,6,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step428953 : Forces 13 101 15 [2,1,10,0,8,12,7,0,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step428954 : Forces 13 101 15 [2,1,10,14,8,12,7,0,6,0,4,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step428955 : Forces 13 101 15 [2,1,10,0,8,12,7,14,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step428956 : Forces 13 101 15 [2,1,10,0,8,12,7,0,6,14,4,5] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step395658 : Forces 13 101 14 [2,1,10,0,8,12,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step428953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428955⟩, True.intro⟩, step428956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332238 : Forces 13 101 13 [2,1,10,0,8,12,7,0,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395658
  decide +kernel

theorem step428957 : Forces 13 101 15 [2,1,10,0,8,0,7,12,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428958 : Forces 13 101 15 [2,1,10,14,8,0,7,12,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443172 : Forces 13 101 16 [2,1,10,0,8,14,7,12,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443173 : Forces 13 101 16 [2,1,10,15,8,14,7,12,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443174 : Forces 13 101 16 [2,1,10,0,8,14,7,12,6,15,4,5] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step428959 : Forces 13 101 15 [2,1,10,0,8,14,7,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step443172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428960 : Forces 13 101 15 [2,1,10,0,8,0,7,12,6,14,4,5] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step395659 : Forces 13 101 14 [2,1,10,0,8,0,7,12,6,0,4,5] [] Required := by
  refine splitGap ?_ step428957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428958⟩, True.intro⟩, step428959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332239 : Forces 13 101 13 [2,1,10,0,8,0,7,12,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395659
  decide +kernel

theorem step332240 : Forces 13 101 13 [2,1,10,0,8,0,7,0,6,12,4,5] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c631458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step236685 : Forces 13 101 12 [2,1,10,0,8,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step332237⟩, True.intro⟩, step332238⟩, True.intro⟩, step332239⟩, True.intro⟩, step332240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154783 : Forces 13 101 11 [2,1,10,0,8,0,7,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step236685
  decide +kernel

theorem step236686 : Forces 13 101 12 [2,1,0,10,8,0,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236687 : Forces 13 101 12 [2,1,11,10,8,0,7,0,6,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step236688 : Forces 13 101 12 [2,1,0,10,8,11,7,0,6,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236689 : Forces 13 101 12 [2,1,0,10,8,0,7,11,6,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step236690 : Forces 13 101 12 [2,1,0,10,8,0,7,0,6,11,4,5] [] Required := by
  refine priced 9996 [(370,p 0x325a0e4c831439882c518828c2),(1111,p 0x2a4a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step154784 : Forces 13 101 11 [2,1,0,10,8,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236687⟩, True.intro⟩, True.intro⟩, step236688⟩, True.intro⟩, step236689⟩, True.intro⟩, step236690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236691 : Forces 13 101 12 [2,1,0,0,8,10,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395660 : Forces 13 101 14 [2,1,11,0,8,10,7,0,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395661 : Forces 13 101 14 [2,1,11,13,8,10,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443175 : Forces 13 101 16 [2,1,11,0,8,10,7,13,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443176 : Forces 13 101 16 [2,1,11,15,8,10,7,13,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step443177 : Forces 13 101 16 [2,1,11,0,8,10,7,13,6,15,4,5] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step428961 : Forces 13 101 15 [2,1,11,0,8,10,7,13,6,0,4,5] [] Required := by
  refine splitGap ?_ step443175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395662 : Forces 13 101 14 [2,1,11,0,8,10,7,13,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428961
  decide +kernel

theorem step395663 : Forces 13 101 14 [2,1,11,0,8,10,7,0,6,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step332241 : Forces 13 101 13 [2,1,11,0,8,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step395660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395662⟩, True.intro⟩, step395663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236692 : Forces 13 101 12 [2,1,11,0,8,10,7,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step332241
  decide +kernel

theorem step332242 : Forces 13 101 13 [2,1,0,11,8,10,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332243 : Forces 13 101 13 [2,1,12,11,8,10,7,0,6,0,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step332244 : Forces 13 101 13 [2,1,0,11,8,10,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332245 : Forces 13 101 13 [2,1,0,11,8,10,7,0,6,12,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step236693 : Forces 13 101 12 [2,1,0,11,8,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332244⟩, True.intro⟩, step332245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236694 : Forces 13 101 12 [2,1,0,0,8,10,7,11,6,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236695 : Forces 13 101 12 [2,1,0,0,8,10,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step154785 : Forces 13 101 11 [2,1,0,0,8,10,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236692⟩, step236693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236694⟩, True.intro⟩, step236695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236696 : Forces 13 101 12 [2,1,0,0,8,0,7,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395664 : Forces 13 101 14 [2,1,11,0,8,0,7,10,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395665 : Forces 13 101 14 [2,1,11,13,8,0,7,10,6,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c83143188)] ?_
  decide +kernel

theorem step443178 : Forces 13 101 16 [2,1,11,0,8,13,7,10,6,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443179 : Forces 13 101 16 [2,1,11,15,8,13,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step443180 : Forces 13 101 16 [2,1,11,0,8,13,7,10,6,15,4,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step428962 : Forces 13 101 15 [2,1,11,0,8,13,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step443178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395666 : Forces 13 101 14 [2,1,11,0,8,13,7,10,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428962
  decide +kernel

theorem step395667 : Forces 13 101 14 [2,1,11,0,8,0,7,10,6,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step332246 : Forces 13 101 13 [2,1,11,0,8,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step395664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395665⟩, True.intro⟩, step395666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236697 : Forces 13 101 12 [2,1,11,0,8,0,7,10,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step332246
  decide +kernel

theorem step236698 : Forces 13 101 12 [2,1,0,11,8,0,7,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step332247 : Forces 13 101 13 [2,1,0,0,8,11,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step428963 : Forces 13 101 15 [2,1,12,0,8,11,7,10,6,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428964 : Forces 13 101 15 [2,1,12,14,8,11,7,10,6,0,4,5] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step428965 : Forces 13 101 15 [2,1,12,0,8,11,7,10,6,14,4,5] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step395668 : Forces 13 101 14 [2,1,12,0,8,11,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step428963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332248 : Forces 13 101 13 [2,1,12,0,8,11,7,10,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step395668
  decide +kernel

theorem step332249 : Forces 13 101 13 [2,1,0,12,8,11,7,10,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step332250 : Forces 13 101 13 [2,1,0,0,8,11,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236699 : Forces 13 101 12 [2,1,0,0,8,11,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332248⟩, step332249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236700 : Forces 13 101 12 [2,1,0,0,8,0,7,10,6,11,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step154786 : Forces 13 101 11 [2,1,0,0,8,0,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236697⟩, step236698⟩, True.intro⟩, step236699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154787 : Forces 13 101 11 [2,1,0,0,8,0,7,0,6,10,4,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91249 : Forces 13 101 10 [2,1,0,0,8,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154783⟩, step154784⟩, True.intro⟩, step154785⟩, True.intro⟩, step154786⟩, True.intro⟩, step154787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44237 : Forces 13 101 9 [2,1,0,0,8,0,7,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91249
  decide +kernel

theorem step154788 : Forces 13 101 11 [2,1,0,0,0,8,7,0,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step154789 : Forces 13 101 11 [2,1,10,0,0,8,7,0,6,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step236701 : Forces 13 101 12 [2,1,0,10,0,8,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236702 : Forces 13 101 12 [2,1,11,10,0,8,7,0,6,0,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step332251 : Forces 13 101 13 [2,1,0,10,11,8,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332252 : Forces 13 101 13 [2,1,12,10,11,8,7,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332253 : Forces 13 101 13 [2,1,0,10,11,8,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step332254 : Forces 13 101 13 [2,1,0,10,11,8,7,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236703 : Forces 13 101 12 [2,1,0,10,11,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332253⟩, True.intro⟩, step332254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332255 : Forces 13 101 13 [2,1,0,10,0,8,7,11,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332256 : Forces 13 101 13 [2,1,12,10,0,8,7,11,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step395669 : Forces 13 101 14 [2,1,0,10,12,8,7,11,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395670 : Forces 13 101 14 [2,1,13,10,12,8,7,11,6,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step395671 : Forces 13 101 14 [2,1,0,10,12,8,7,11,6,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step332257 : Forces 13 101 13 [2,1,0,10,12,8,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step395669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332258 : Forces 13 101 13 [2,1,0,10,0,8,7,11,6,12,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step236704 : Forces 13 101 12 [2,1,0,10,0,8,7,11,6,0,4,5] [] Required := by
  refine splitGap ?_ step332255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332256⟩, True.intro⟩, step332257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236705 : Forces 13 101 12 [2,1,0,10,0,8,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154790 : Forces 13 101 11 [2,1,0,10,0,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236702⟩, True.intro⟩, step236703⟩, True.intro⟩, True.intro⟩, step236704⟩, True.intro⟩, step236705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236706 : Forces 13 101 12 [2,1,0,0,10,8,7,0,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395672 : Forces 13 101 14 [2,1,11,0,10,8,7,0,6,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395673 : Forces 13 101 14 [2,1,11,13,10,8,7,0,6,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step448901 : Forces 13 101 17 [2,1,11,0,10,8,7,13,6,0,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448902 : Forces 13 101 17 [2,1,11,16,10,8,7,13,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step448903 : Forces 13 101 17 [2,1,11,0,10,8,7,13,6,16,4,5] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443181 : Forces 13 101 16 [2,1,11,0,10,8,7,13,6,0,4,5] [] Required := by
  refine splitGap ?_ step448901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428966 : Forces 13 101 15 [2,1,11,0,10,8,7,13,6,0,4,5] [] Required := by
  refine advance 5 7 ?_ step443181
  decide +kernel

theorem step395674 : Forces 13 101 14 [2,1,11,0,10,8,7,13,6,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428966
  decide +kernel

theorem step395675 : Forces 13 101 14 [2,1,11,0,10,8,7,0,6,13,4,5] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step332259 : Forces 13 101 13 [2,1,11,0,10,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step395672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395674⟩, True.intro⟩, step395675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236707 : Forces 13 101 12 [2,1,11,0,10,8,7,0,6,0,4,5] [] Required := by
  refine advance 1 3 ?_ step332259
  decide +kernel

theorem step332260 : Forces 13 101 13 [2,1,0,11,10,8,7,0,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332261 : Forces 13 101 13 [2,1,12,11,10,8,7,0,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332262 : Forces 13 101 13 [2,1,0,11,10,8,7,12,6,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step332263 : Forces 13 101 13 [2,1,0,11,10,8,7,0,6,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236708 : Forces 13 101 12 [2,1,0,11,10,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step332260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332262⟩, True.intro⟩, step332263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236709 : Forces 13 101 12 [2,1,0,0,10,8,7,11,6,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step236710 : Forces 13 101 12 [2,1,0,0,10,8,7,0,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154791 : Forces 13 101 11 [2,1,0,0,10,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step236706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236707⟩, step236708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236709⟩, True.intro⟩, step236710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236711 : Forces 13 101 12 [2,1,0,0,0,8,7,10,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236712 : Forces 13 101 12 [2,1,11,0,0,8,7,10,6,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step332264 : Forces 13 101 13 [2,1,0,11,0,8,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332265 : Forces 13 101 13 [2,1,12,11,0,8,7,10,6,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step332266 : Forces 13 101 13 [2,1,0,11,12,8,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step332267 : Forces 13 101 13 [2,1,0,11,0,8,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236713 : Forces 13 101 12 [2,1,0,11,0,8,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332265⟩, True.intro⟩, step332266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332268 : Forces 13 101 13 [2,1,0,0,11,8,7,10,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332269 : Forces 13 101 13 [2,1,12,0,11,8,7,10,6,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step332270 : Forces 13 101 13 [2,1,0,12,11,8,7,10,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step332271 : Forces 13 101 13 [2,1,0,0,11,8,7,10,6,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236714 : Forces 13 101 12 [2,1,0,0,11,8,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step332268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332269⟩, step332270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236715 : Forces 13 101 12 [2,1,0,0,0,8,7,10,6,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154792 : Forces 13 101 11 [2,1,0,0,0,8,7,10,6,0,4,5] [] Required := by
  refine splitGap ?_ step236711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236712⟩, step236713⟩, step236714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154793 : Forces 13 101 11 [2,1,0,0,0,8,7,0,6,10,4,5] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step91250 : Forces 13 101 10 [2,1,0,0,0,8,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step154788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154789⟩, step154790⟩, step154791⟩, True.intro⟩, True.intro⟩, step154792⟩, True.intro⟩, step154793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44238 : Forces 13 101 9 [2,1,0,0,0,8,7,0,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91250
  decide +kernel

theorem step44239 : Forces 13 101 9 [2,1,0,0,0,0,7,8,6,0,4,5] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step44240 : Forces 13 101 9 [2,1,0,0,0,0,7,0,6,8,4,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19693 : Forces 13 101 8 [2,1,0,0,0,0,7,0,6,0,4,5] [] Required := by
  refine splitGap ?_ step44234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44235⟩, step44236⟩, step44237⟩, step44238⟩, True.intro⟩, step44239⟩, True.intro⟩, step44240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44241 : Forces 13 101 9 [2,1,0,0,0,0,0,7,6,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step44242 : Forces 13 101 9 [2,1,8,0,0,0,0,7,6,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44243 : Forces 13 101 9 [2,1,0,8,0,0,0,7,6,0,4,5] [] Required := by
  refine priced 10002 [(641,p 0x3262923148269a239482c518828c2),(128,p 0x32629231482699e31482c518828c2),(257,p 0x3262922d482699e31482c518828c2),(128,p 0x3262922d482699a314824418820c2),(769,p 0x1e318c)] ?_
  decide +kernel

theorem step44244 : Forces 13 101 9 [2,1,0,0,8,0,0,7,6,0,4,5] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step154794 : Forces 13 101 11 [2,1,0,0,0,8,0,7,6,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step154795 : Forces 13 101 11 [2,1,10,0,0,8,0,7,6,0,4,5] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step236716 : Forces 13 101 12 [2,1,0,10,0,8,0,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236717 : Forces 13 101 12 [2,1,11,10,0,8,0,7,6,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236718 : Forces 13 101 12 [2,1,0,10,11,8,0,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step332272 : Forces 13 101 13 [2,1,0,10,0,8,11,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332273 : Forces 13 101 13 [2,1,12,10,0,8,11,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step332274 : Forces 13 101 13 [2,1,0,10,12,8,11,7,6,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332275 : Forces 13 101 13 [2,1,0,10,0,8,11,7,6,12,4,5] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step236719 : Forces 13 101 12 [2,1,0,10,0,8,11,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step332272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332273⟩, True.intro⟩, step332274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236720 : Forces 13 101 12 [2,1,0,10,0,8,0,7,6,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154796 : Forces 13 101 11 [2,1,0,10,0,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step236716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236717⟩, True.intro⟩, step236718⟩, True.intro⟩, step236719⟩, True.intro⟩, True.intro⟩, step236720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154797 : Forces 13 101 11 [2,1,0,0,10,8,0,7,6,0,4,5] [] Required := by
  refine priced 99 [(2,p 0x19314918a41724e612728f34618830c2),(5,p 0x19314918a41524e612728d2c518828c2),(3,p 0x19314918a41324e610728d2c518828c2),(1,p 0xe73891c318818c2)] ?_
  decide +kernel

theorem step236721 : Forces 13 101 12 [2,1,0,0,0,8,10,7,6,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236722 : Forces 13 101 12 [2,1,11,0,0,8,10,7,6,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32629231481e68a41842082102),(2,p 0x162108)] ?_
  decide +kernel

theorem step332276 : Forces 13 101 13 [2,1,0,11,0,8,10,7,6,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332277 : Forces 13 101 13 [2,1,12,11,0,8,10,7,6,0,4,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step332278 : Forces 13 101 13 [2,1,0,11,12,8,10,7,6,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step332279 : Forces 13 101 13 [2,1,0,11,0,8,10,7,6,12,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step236723 : Forces 13 101 12 [2,1,0,11,0,8,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step332276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332277⟩, True.intro⟩, step332278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236724 : Forces 13 101 12 [2,1,0,0,11,8,10,7,6,0,4,5] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step236725 : Forces 13 101 12 [2,1,0,0,0,8,10,7,6,11,4,5] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step154798 : Forces 13 101 11 [2,1,0,0,0,8,10,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step236721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236722⟩, step236723⟩, step236724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154799 : Forces 13 101 11 [2,1,0,0,0,8,0,7,6,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step91251 : Forces 13 101 10 [2,1,0,0,0,8,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step154794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154795⟩, step154796⟩, step154797⟩, True.intro⟩, step154798⟩, True.intro⟩, True.intro⟩, step154799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44245 : Forces 13 101 9 [2,1,0,0,0,8,0,7,6,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91251
  decide +kernel

theorem step44246 : Forces 13 101 9 [2,1,0,0,0,0,8,7,6,0,4,5] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step44247 : Forces 13 101 9 [2,1,0,0,0,0,0,7,6,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step19694 : Forces 13 101 8 [2,1,0,0,0,0,0,7,6,0,4,5] [] Required := by
  refine splitGap ?_ step44241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44242⟩, step44243⟩, step44244⟩, step44245⟩, step44246⟩, True.intro⟩, True.intro⟩, step44247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19695 : Forces 13 101 8 [2,1,0,0,0,0,0,0,6,7,4,5] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step19696 : Forces 13 101 8 [2,1,0,0,0,0,0,0,0,6,4,5] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step19697 : Forces 13 101 8 [2,1,7,0,0,0,0,0,0,6,4,5] [] Required := by
  refine collision 0 3 9 11 10 ?_
  decide +kernel

theorem step19698 : Forces 13 101 8 [2,1,0,7,0,0,0,0,0,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x329a279a294824418820c2),(1666,p 0x9a279a294a),(3334,p 0x2279a294a)] ?_
  decide +kernel

theorem step19699 : Forces 13 101 8 [2,1,0,0,7,0,0,0,0,6,4,5] [] Required := by
  refine priced 10000 [(476,p 0x32ba688e628d2c518828c2),(953,p 0x2e9a278c628b1c318818c2),(476,p 0x2e8a278c628b1c318818c2),(476,p 0x2a8a268c628b1c318818c2),(1905,p 0x113c63182108)] ?_
  decide +kernel

theorem step19700 : Forces 13 101 8 [2,1,0,0,0,7,0,0,0,6,4,5] [] Required := by
  refine priced 9 [(1,p 0x32ba241cc3cd24418820c2),(1,p 0x2a8a239cc34b1c318818c2),(1,p 0x111ce7162108)] ?_
  decide +kernel

theorem step44248 : Forces 13 101 9 [2,1,0,0,0,0,7,0,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44249 : Forces 13 101 9 [2,1,8,0,0,0,7,0,0,6,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step236726 : Forces 13 101 12 [2,1,0,8,0,0,7,0,0,6,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step236727 : Forces 13 101 12 [2,1,11,8,0,0,7,0,0,6,4,5] [] Required := by
  refine priced 2 [(1,p 0x1344841c7962948)] ?_
  decide +kernel

theorem step332280 : Forces 13 101 13 [2,1,0,8,11,0,7,0,0,6,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332281 : Forces 13 101 13 [2,1,12,8,11,0,7,0,0,6,4,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step332282 : Forces 13 101 13 [2,1,0,8,11,12,7,0,0,6,4,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step332283 : Forces 13 101 13 [2,1,0,8,11,0,7,12,0,6,4,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step332284 : Forces 13 101 13 [2,1,0,8,11,0,7,0,12,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0x1321071e318a24418820c2),(5000,p 0x8420318c)] ?_
  decide +kernel

theorem step236728 : Forces 13 101 12 [2,1,0,8,11,0,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step332280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332281⟩, True.intro⟩, True.intro⟩, step332282⟩, True.intro⟩, step332283⟩, step332284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236729 : Forces 13 101 12 [2,1,0,8,0,11,7,0,0,6,4,5] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step236730 : Forces 13 101 12 [2,1,0,8,0,0,7,11,0,6,4,5] [] Required := by
  refine priced 9 [(1,p 0xc94940949c89e314824418820c2),(1,p 0xa4a479629481c318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step236731 : Forces 13 101 12 [2,1,0,8,0,0,7,0,11,6,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154800 : Forces 13 101 11 [2,1,0,8,0,0,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step236726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236727⟩, True.intro⟩, step236728⟩, step236729⟩, True.intro⟩, step236730⟩, step236731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91252 : Forces 13 101 10 [2,1,0,8,0,0,7,0,0,6,4,5] [] Required := by
  refine advance 9 11 ?_ step154800
  decide +kernel

theorem step44250 : Forces 13 101 9 [2,1,0,8,0,0,7,0,0,6,4,5] [] Required := by
  refine advance 10 12 ?_ step91252
  decide +kernel

theorem step44251 : Forces 13 101 9 [2,1,0,0,8,0,7,0,0,6,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x174c841c78c628b1c318818c2),(1666,p 0x1544841c78c628b1c318818c2),(1667,p 0x84202108),(1667,p 0x2108)] ?_
  decide +kernel

theorem step44252 : Forces 13 101 9 [2,1,0,0,0,8,7,0,0,6,4,5] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step44253 : Forces 13 101 9 [2,1,0,0,0,0,7,8,0,6,4,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step44254 : Forces 13 101 9 [2,1,0,0,0,0,7,0,8,6,4,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19701 : Forces 13 101 8 [2,1,0,0,0,0,7,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step44248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44249⟩, step44250⟩, step44251⟩, step44252⟩, True.intro⟩, step44253⟩, step44254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44255 : Forces 13 101 9 [2,1,0,0,0,0,0,7,0,6,4,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step44256 : Forces 13 101 9 [2,1,8,0,0,0,0,7,0,6,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44257 : Forces 13 101 9 [2,1,0,8,0,0,0,7,0,6,4,5] [] Required := by
  refine priced 8 [(1,p 0x192d282689e31482c518820c2),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step44258 : Forces 13 101 9 [2,1,0,0,8,0,0,7,0,6,4,5] [] Required := by
  refine priced 10002 [(667,p 0x19312826890628d2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(1333,p 0x3c63182108)] ?_
  decide +kernel

theorem step44259 : Forces 13 101 9 [2,1,0,0,0,8,0,7,0,6,4,5] [] Required := by
  refine priced 9 [(1,p 0x1929282241cc3cd24418820c2),(1,p 0x1525282239cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step44260 : Forces 13 101 9 [2,1,0,0,0,0,8,7,0,6,4,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step44261 : Forces 13 101 9 [2,1,0,0,0,0,0,7,8,6,4,5] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step19702 : Forces 13 101 8 [2,1,0,0,0,0,0,7,0,6,4,5] [] Required := by
  refine splitGap ?_ step44255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44256⟩, step44257⟩, step44258⟩, step44259⟩, step44260⟩, True.intro⟩, step44261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19703 : Forces 13 101 8 [2,1,0,0,0,0,0,0,7,6,4,5] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step8974 : Forces 13 101 7 [2,1,0,0,0,0,0,0,0,6,4,5] [] Required := by
  refine splitGap ?_ step19696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19697⟩, step19698⟩, step19699⟩, step19700⟩, step19701⟩, step19702⟩, step19703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3396 : Forces 13 101 6 [2,1,0,0,0,0,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x6596594d344f2c518828c2),(1,p 0x6596534d13cd24418820c2),(1,p 0x6594d344f34b1c318818c2)] ?_
  decide +kernel

theorem step3397 : Forces 13 101 6 [2,1,5,0,0,0,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(136,p 0x32cb2caa9a668c41862083102),(170,p 0x32cb2ca69a268c41862082902),(68,p 0x32cb2aa68a268a41852082902),(204,p 0x32cb2aa689e58a41852082902),(204,p 0x32cb2aa689e58841842082102),(136,p 0x32cb29a689e58841842082102),(68,p 0x32caa9a689e58841842082102),(443,p 0x32caa9a289e58841842082102),(918,p 0xcaa9a279a294a)] ?_
  decide +kernel

theorem step8975 : Forces 13 101 7 [2,1,0,5,0,0,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step8976 : Forces 13 101 7 [2,1,6,5,0,0,0,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

end Pure13L101
