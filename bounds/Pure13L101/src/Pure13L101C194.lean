import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24615 : Forces 13 101 9 [1,2,0,0,0,0,6,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24616 : Forces 13 101 9 [1,2,8,0,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step106659 : Forces 13 101 11 [1,2,0,8,0,0,6,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106660 : Forces 13 101 11 [1,2,10,8,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step172764 : Forces 13 101 12 [1,2,0,8,10,0,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172765 : Forces 13 101 12 [1,2,11,8,10,0,6,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step260769 : Forces 13 101 13 [1,2,0,8,10,11,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260770 : Forces 13 101 13 [1,2,12,8,10,11,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step260771 : Forces 13 101 13 [1,2,0,8,10,11,6,12,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step260772 : Forces 13 101 13 [1,2,0,8,10,11,6,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172766 : Forces 13 101 12 [1,2,0,8,10,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260771⟩, True.intro⟩, step260772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172767 : Forces 13 101 12 [1,2,0,8,10,0,6,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172768 : Forces 13 101 12 [1,2,0,8,10,0,6,0,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106661 : Forces 13 101 11 [1,2,0,8,10,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172765⟩, True.intro⟩, True.intro⟩, step172766⟩, True.intro⟩, step172767⟩, True.intro⟩, step172768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172769 : Forces 13 101 12 [1,2,0,8,0,10,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step260773 : Forces 13 101 13 [1,2,11,8,0,10,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step260774 : Forces 13 101 13 [1,2,11,8,12,10,6,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 6 22 ?_
  decide +kernel

theorem step260775 : Forces 13 101 13 [1,2,11,8,0,10,6,12,7,0,5,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step260776 : Forces 13 101 13 [1,2,11,8,0,10,6,0,7,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step172770 : Forces 13 101 12 [1,2,11,8,0,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260774⟩, True.intro⟩, True.intro⟩, step260775⟩, True.intro⟩, step260776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260777 : Forces 13 101 13 [1,2,0,8,11,10,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260778 : Forces 13 101 13 [1,2,12,8,11,10,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step260779 : Forces 13 101 13 [1,2,0,8,11,10,6,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260780 : Forces 13 101 13 [1,2,0,8,11,10,6,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step172771 : Forces 13 101 12 [1,2,0,8,11,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260779⟩, True.intro⟩, step260780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260781 : Forces 13 101 13 [1,2,0,8,0,10,6,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step352239 : Forces 13 101 14 [1,2,12,8,0,10,6,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step352240 : Forces 13 101 14 [1,2,12,8,13,10,6,11,7,0,5,4] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step352241 : Forces 13 101 14 [1,2,12,8,0,10,6,11,7,13,5,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step260782 : Forces 13 101 13 [1,2,12,8,0,10,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step352239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352242 : Forces 13 101 14 [1,2,0,8,12,10,6,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352243 : Forces 13 101 14 [1,2,13,8,12,10,6,11,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step352244 : Forces 13 101 14 [1,2,0,8,12,10,6,11,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step260783 : Forces 13 101 13 [1,2,0,8,12,10,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step352242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260784 : Forces 13 101 13 [1,2,0,8,0,10,6,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172772 : Forces 13 101 12 [1,2,0,8,0,10,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step260781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260782⟩, True.intro⟩, step260783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172773 : Forces 13 101 12 [1,2,0,8,0,10,6,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106662 : Forces 13 101 11 [1,2,0,8,0,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172770⟩, True.intro⟩, step172771⟩, True.intro⟩, True.intro⟩, step172772⟩, True.intro⟩, step172773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172774 : Forces 13 101 12 [1,2,0,8,0,0,6,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172775 : Forces 13 101 12 [1,2,11,8,0,0,6,10,7,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step260785 : Forces 13 101 13 [1,2,0,8,11,0,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260786 : Forces 13 101 13 [1,2,12,8,11,0,6,10,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step260787 : Forces 13 101 13 [1,2,0,8,11,12,6,10,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step260788 : Forces 13 101 13 [1,2,0,8,11,0,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172776 : Forces 13 101 12 [1,2,0,8,11,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260786⟩, True.intro⟩, True.intro⟩, step260787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172777 : Forces 13 101 12 [1,2,0,8,0,11,6,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step172778 : Forces 13 101 12 [1,2,0,8,0,0,6,10,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106663 : Forces 13 101 11 [1,2,0,8,0,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step172774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172775⟩, True.intro⟩, step172776⟩, step172777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172779 : Forces 13 101 12 [1,2,0,8,0,0,6,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step172780 : Forces 13 101 12 [1,2,11,8,0,0,6,0,7,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step172781 : Forces 13 101 12 [1,2,0,8,11,0,6,0,7,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step172782 : Forces 13 101 12 [1,2,0,8,0,11,6,0,7,10,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step172783 : Forces 13 101 12 [1,2,0,8,0,0,6,11,7,10,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106664 : Forces 13 101 11 [1,2,0,8,0,0,6,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step172779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172780⟩, True.intro⟩, step172781⟩, step172782⟩, True.intro⟩, step172783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55027 : Forces 13 101 10 [1,2,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106660⟩, True.intro⟩, step106661⟩, step106662⟩, True.intro⟩, step106663⟩, True.intro⟩, step106664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24617 : Forces 13 101 9 [1,2,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55027
  decide +kernel

theorem step106665 : Forces 13 101 11 [1,2,0,0,8,0,6,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172784 : Forces 13 101 12 [1,2,10,0,8,0,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step172785 : Forces 13 101 12 [1,2,10,11,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step405449 : Forces 13 101 15 [1,2,10,0,8,11,6,0,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432763 : Forces 13 101 16 [1,2,10,14,8,11,6,0,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step432764 : Forces 13 101 16 [1,2,10,14,8,11,6,15,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step432765 : Forces 13 101 16 [1,2,10,14,8,11,6,0,7,15,5,4] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step405450 : Forces 13 101 15 [1,2,10,14,8,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step432763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432764⟩, True.intro⟩, step432765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432766 : Forces 13 101 16 [1,2,10,0,8,11,6,14,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432767 : Forces 13 101 16 [1,2,10,15,8,11,6,14,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step432768 : Forces 13 101 16 [1,2,10,0,8,11,6,14,7,15,5,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step405451 : Forces 13 101 15 [1,2,10,0,8,11,6,14,7,0,5,4] [] Required := by
  refine splitGap ?_ step432766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405452 : Forces 13 101 15 [1,2,10,0,8,11,6,0,7,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step352245 : Forces 13 101 14 [1,2,10,0,8,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step405449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405451⟩, True.intro⟩, step405452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260789 : Forces 13 101 13 [1,2,10,0,8,11,6,0,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352245
  decide +kernel

theorem step172786 : Forces 13 101 12 [1,2,10,0,8,11,6,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step260789
  decide +kernel

theorem step405453 : Forces 13 101 15 [1,2,10,0,8,0,6,11,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405454 : Forces 13 101 15 [1,2,10,14,8,0,6,11,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step432769 : Forces 13 101 16 [1,2,10,0,8,14,6,11,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432770 : Forces 13 101 16 [1,2,10,15,8,14,6,11,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step432771 : Forces 13 101 16 [1,2,10,0,8,14,6,11,7,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405455 : Forces 13 101 15 [1,2,10,0,8,14,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step432769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432772 : Forces 13 101 16 [1,2,10,0,8,0,6,11,7,14,5,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step432773 : Forces 13 101 16 [1,2,10,15,8,0,6,11,7,14,5,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step432774 : Forces 13 101 16 [1,2,10,0,8,15,6,11,7,14,5,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step405456 : Forces 13 101 15 [1,2,10,0,8,0,6,11,7,14,5,4] [] Required := by
  refine splitGap ?_ step432772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432773⟩, True.intro⟩, step432774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352246 : Forces 13 101 14 [1,2,10,0,8,0,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step405453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405454⟩, True.intro⟩, step405455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260790 : Forces 13 101 13 [1,2,10,0,8,0,6,11,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352246
  decide +kernel

theorem step172787 : Forces 13 101 12 [1,2,10,0,8,0,6,11,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step260790
  decide +kernel

theorem step172788 : Forces 13 101 12 [1,2,10,0,8,0,6,0,7,11,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step106666 : Forces 13 101 11 [1,2,10,0,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172785⟩, True.intro⟩, step172786⟩, True.intro⟩, step172787⟩, True.intro⟩, step172788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172789 : Forces 13 101 12 [1,2,0,10,8,0,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172790 : Forces 13 101 12 [1,2,11,10,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step260791 : Forces 13 101 13 [1,2,0,10,8,11,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260792 : Forces 13 101 13 [1,2,12,10,8,11,6,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step260793 : Forces 13 101 13 [1,2,0,10,8,11,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step260794 : Forces 13 101 13 [1,2,0,10,8,11,6,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step172791 : Forces 13 101 12 [1,2,0,10,8,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260793⟩, True.intro⟩, step260794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172792 : Forces 13 101 12 [1,2,0,10,8,0,6,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step172793 : Forces 13 101 12 [1,2,0,10,8,0,6,0,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106667 : Forces 13 101 11 [1,2,0,10,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172790⟩, True.intro⟩, True.intro⟩, step172791⟩, True.intro⟩, step172792⟩, True.intro⟩, step172793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172794 : Forces 13 101 12 [1,2,0,0,8,10,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step260795 : Forces 13 101 13 [1,2,11,0,8,10,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step260796 : Forces 13 101 13 [1,2,11,12,8,10,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step260797 : Forces 13 101 13 [1,2,11,0,8,10,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260798 : Forces 13 101 13 [1,2,11,0,8,10,6,0,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step172795 : Forces 13 101 12 [1,2,11,0,8,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step260796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260797⟩, True.intro⟩, step260798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260799 : Forces 13 101 13 [1,2,0,11,8,10,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260800 : Forces 13 101 13 [1,2,12,11,8,10,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step260801 : Forces 13 101 13 [1,2,0,11,8,10,6,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step260802 : Forces 13 101 13 [1,2,0,11,8,10,6,0,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step172796 : Forces 13 101 12 [1,2,0,11,8,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260801⟩, True.intro⟩, step260802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172797 : Forces 13 101 12 [1,2,0,0,8,10,6,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172798 : Forces 13 101 12 [1,2,0,0,8,10,6,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106668 : Forces 13 101 11 [1,2,0,0,8,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172795⟩, step172796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172797⟩, True.intro⟩, step172798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172799 : Forces 13 101 12 [1,2,0,0,8,0,6,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step260803 : Forces 13 101 13 [1,2,11,0,8,0,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step260804 : Forces 13 101 13 [1,2,11,12,8,0,6,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step432775 : Forces 13 101 16 [1,2,11,0,8,12,6,10,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432776 : Forces 13 101 16 [1,2,11,15,8,12,6,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step432777 : Forces 13 101 16 [1,2,11,0,8,12,6,10,7,15,5,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step405457 : Forces 13 101 15 [1,2,11,0,8,12,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step432775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352247 : Forces 13 101 14 [1,2,11,0,8,12,6,10,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405457
  decide +kernel

theorem step260805 : Forces 13 101 13 [1,2,11,0,8,12,6,10,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352247
  decide +kernel

theorem step260806 : Forces 13 101 13 [1,2,11,0,8,0,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172800 : Forces 13 101 12 [1,2,11,0,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step260804⟩, True.intro⟩, step260805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260807 : Forces 13 101 13 [1,2,0,11,8,0,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260808 : Forces 13 101 13 [1,2,12,11,8,0,6,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step352248 : Forces 13 101 14 [1,2,0,11,8,12,6,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352249 : Forces 13 101 14 [1,2,13,11,8,12,6,10,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352250 : Forces 13 101 14 [1,2,0,11,8,12,6,10,7,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step260809 : Forces 13 101 13 [1,2,0,11,8,12,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step352248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260810 : Forces 13 101 13 [1,2,0,11,8,0,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172801 : Forces 13 101 12 [1,2,0,11,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260808⟩, True.intro⟩, True.intro⟩, step260809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172802 : Forces 13 101 12 [1,2,0,0,8,11,6,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step172803 : Forces 13 101 12 [1,2,0,0,8,0,6,10,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106669 : Forces 13 101 11 [1,2,0,0,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step172799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172800⟩, step172801⟩, True.intro⟩, step172802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172804 : Forces 13 101 12 [1,2,0,0,8,0,6,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172805 : Forces 13 101 12 [1,2,11,0,8,0,6,0,7,10,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step172806 : Forces 13 101 12 [1,2,0,11,8,0,6,0,7,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step172807 : Forces 13 101 12 [1,2,0,0,8,11,6,0,7,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step172808 : Forces 13 101 12 [1,2,0,0,8,0,6,11,7,10,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106670 : Forces 13 101 11 [1,2,0,0,8,0,6,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step172804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172805⟩, step172806⟩, True.intro⟩, step172807⟩, True.intro⟩, step172808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55028 : Forces 13 101 10 [1,2,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106666⟩, step106667⟩, True.intro⟩, step106668⟩, True.intro⟩, step106669⟩, True.intro⟩, step106670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24618 : Forces 13 101 9 [1,2,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55028
  decide +kernel

theorem step106671 : Forces 13 101 11 [1,2,0,0,0,8,6,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step106672 : Forces 13 101 11 [1,2,10,0,0,8,6,0,7,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step172809 : Forces 13 101 12 [1,2,0,10,0,8,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step172810 : Forces 13 101 12 [1,2,11,10,0,8,6,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260811 : Forces 13 101 13 [1,2,0,10,11,8,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260812 : Forces 13 101 13 [1,2,12,10,11,8,6,0,7,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260813 : Forces 13 101 13 [1,2,0,10,11,8,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step260814 : Forces 13 101 13 [1,2,0,10,11,8,6,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172811 : Forces 13 101 12 [1,2,0,10,11,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260813⟩, True.intro⟩, step260814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260815 : Forces 13 101 13 [1,2,0,10,0,8,6,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260816 : Forces 13 101 13 [1,2,12,10,0,8,6,11,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step352251 : Forces 13 101 14 [1,2,0,10,12,8,6,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352252 : Forces 13 101 14 [1,2,13,10,12,8,6,11,7,0,5,4] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step352253 : Forces 13 101 14 [1,2,0,10,12,8,6,11,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260817 : Forces 13 101 13 [1,2,0,10,12,8,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step352251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260818 : Forces 13 101 13 [1,2,0,10,0,8,6,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172812 : Forces 13 101 12 [1,2,0,10,0,8,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step260815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260816⟩, True.intro⟩, step260817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260819 : Forces 13 101 13 [1,2,0,10,0,8,6,0,7,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260820 : Forces 13 101 13 [1,2,12,10,0,8,6,0,7,11,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260821 : Forces 13 101 13 [1,2,0,10,12,8,6,0,7,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step260822 : Forces 13 101 13 [1,2,0,10,0,8,6,12,7,11,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step172813 : Forces 13 101 12 [1,2,0,10,0,8,6,0,7,11,5,4] [] Required := by
  refine splitGap ?_ step260819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260820⟩, True.intro⟩, step260821⟩, True.intro⟩, True.intro⟩, step260822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106673 : Forces 13 101 11 [1,2,0,10,0,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172810⟩, True.intro⟩, step172811⟩, True.intro⟩, True.intro⟩, step172812⟩, True.intro⟩, step172813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172814 : Forces 13 101 12 [1,2,0,0,10,8,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step172815 : Forces 13 101 12 [1,2,11,0,10,8,6,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260823 : Forces 13 101 13 [1,2,0,11,10,8,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step260824 : Forces 13 101 13 [1,2,12,11,10,8,6,0,7,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260825 : Forces 13 101 13 [1,2,0,11,10,8,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step260826 : Forces 13 101 13 [1,2,0,11,10,8,6,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step172816 : Forces 13 101 12 [1,2,0,11,10,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step260823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260825⟩, True.intro⟩, step260826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172817 : Forces 13 101 12 [1,2,0,0,10,8,6,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step172818 : Forces 13 101 12 [1,2,0,0,10,8,6,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step106674 : Forces 13 101 11 [1,2,0,0,10,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step172814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172815⟩, step172816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172817⟩, True.intro⟩, step172818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172819 : Forces 13 101 12 [1,2,0,0,0,8,6,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172820 : Forces 13 101 12 [1,2,11,0,0,8,6,10,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260827 : Forces 13 101 13 [1,2,0,11,0,8,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260828 : Forces 13 101 13 [1,2,12,11,0,8,6,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step260829 : Forces 13 101 13 [1,2,0,11,12,8,6,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step260830 : Forces 13 101 13 [1,2,0,11,0,8,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172821 : Forces 13 101 12 [1,2,0,11,0,8,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260828⟩, True.intro⟩, step260829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260831 : Forces 13 101 13 [1,2,0,0,11,8,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260832 : Forces 13 101 13 [1,2,12,0,11,8,6,10,7,0,5,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step260833 : Forces 13 101 13 [1,2,0,12,11,8,6,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step260834 : Forces 13 101 13 [1,2,0,0,11,8,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172822 : Forces 13 101 12 [1,2,0,0,11,8,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step260831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260832⟩, step260833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172823 : Forces 13 101 12 [1,2,0,0,0,8,6,10,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106675 : Forces 13 101 11 [1,2,0,0,0,8,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step172819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172820⟩, step172821⟩, step172822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172824 : Forces 13 101 12 [1,2,0,0,0,8,6,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step172825 : Forces 13 101 12 [1,2,11,0,0,8,6,0,7,10,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step260835 : Forces 13 101 13 [1,2,0,11,0,8,6,0,7,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step260836 : Forces 13 101 13 [1,2,12,11,0,8,6,0,7,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step260837 : Forces 13 101 13 [1,2,0,11,12,8,6,0,7,10,5,4] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step260838 : Forces 13 101 13 [1,2,0,11,0,8,6,12,7,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step172826 : Forces 13 101 12 [1,2,0,11,0,8,6,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step260835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260836⟩, True.intro⟩, step260837⟩, True.intro⟩, True.intro⟩, step260838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172827 : Forces 13 101 12 [1,2,0,0,11,8,6,0,7,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step172828 : Forces 13 101 12 [1,2,0,0,0,8,6,11,7,10,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106676 : Forces 13 101 11 [1,2,0,0,0,8,6,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step172824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172825⟩, step172826⟩, step172827⟩, True.intro⟩, True.intro⟩, step172828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55029 : Forces 13 101 10 [1,2,0,0,0,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step106671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106672⟩, step106673⟩, step106674⟩, True.intro⟩, True.intro⟩, step106675⟩, True.intro⟩, step106676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24619 : Forces 13 101 9 [1,2,0,0,0,8,6,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55029
  decide +kernel

theorem step106677 : Forces 13 101 11 [1,2,0,0,0,0,6,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step106678 : Forces 13 101 11 [1,2,10,0,0,0,6,8,7,0,5,4] [] Required := by
  refine priced 9998 [(714,p 0x19314918a40b51c9a268a41852082902),(2143,p 0xa5287962108)] ?_
  decide +kernel

theorem step172829 : Forces 13 101 12 [1,2,0,10,0,0,6,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step172830 : Forces 13 101 12 [1,2,11,10,0,0,6,8,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step172831 : Forces 13 101 12 [1,2,0,10,11,0,6,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step260839 : Forces 13 101 13 [1,2,0,10,0,11,6,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260840 : Forces 13 101 13 [1,2,12,10,0,11,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step352254 : Forces 13 101 14 [1,2,0,10,12,11,6,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352255 : Forces 13 101 14 [1,2,13,10,12,11,6,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step352256 : Forces 13 101 14 [1,2,0,10,12,11,6,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step260841 : Forces 13 101 13 [1,2,0,10,12,11,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step352254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260842 : Forces 13 101 13 [1,2,0,10,0,11,6,8,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step172832 : Forces 13 101 12 [1,2,0,10,0,11,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260840⟩, True.intro⟩, step260841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172833 : Forces 13 101 12 [1,2,0,10,0,0,6,8,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106679 : Forces 13 101 11 [1,2,0,10,0,0,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step172829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172830⟩, True.intro⟩, step172831⟩, step172832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172834 : Forces 13 101 12 [1,2,0,0,10,0,6,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step172835 : Forces 13 101 12 [1,2,11,0,10,0,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172836 : Forces 13 101 12 [1,2,0,11,10,0,6,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step172837 : Forces 13 101 12 [1,2,0,0,10,11,6,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step172838 : Forces 13 101 12 [1,2,0,0,10,0,6,8,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106680 : Forces 13 101 11 [1,2,0,0,10,0,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step172834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172835⟩, step172836⟩, True.intro⟩, step172837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172839 : Forces 13 101 12 [1,2,0,0,0,10,6,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step172840 : Forces 13 101 12 [1,2,11,0,0,10,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step260843 : Forces 13 101 13 [1,2,0,11,0,10,6,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step260844 : Forces 13 101 13 [1,2,12,11,0,10,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step352257 : Forces 13 101 14 [1,2,0,11,12,10,6,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352258 : Forces 13 101 14 [1,2,13,11,12,10,6,8,7,0,5,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step352259 : Forces 13 101 14 [1,2,0,11,12,10,6,8,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step260845 : Forces 13 101 13 [1,2,0,11,12,10,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step352257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260846 : Forces 13 101 13 [1,2,0,11,0,10,6,8,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step172841 : Forces 13 101 12 [1,2,0,11,0,10,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step260843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260844⟩, True.intro⟩, step260845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172842 : Forces 13 101 12 [1,2,0,0,11,10,6,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step172843 : Forces 13 101 12 [1,2,0,0,0,10,6,8,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step106681 : Forces 13 101 11 [1,2,0,0,0,10,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step172839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172840⟩, step172841⟩, step172842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106682 : Forces 13 101 11 [1,2,0,0,0,0,6,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step55030 : Forces 13 101 10 [1,2,0,0,0,0,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step106677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106678⟩, step106679⟩, step106680⟩, step106681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24620 : Forces 13 101 9 [1,2,0,0,0,0,6,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55030
  decide +kernel

theorem step24621 : Forces 13 101 9 [1,2,0,0,0,0,6,0,7,8,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11067 : Forces 13 101 8 [1,2,0,0,0,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step24615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24616⟩, step24617⟩, step24618⟩, step24619⟩, True.intro⟩, step24620⟩, True.intro⟩, step24621⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
