import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24692 : Forces 13 101 9 [1,2,0,0,0,0,7,0,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24693 : Forces 13 101 9 [1,2,8,0,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a)] ?_
  decide +kernel

theorem step106941 : Forces 13 101 11 [1,2,0,8,0,0,7,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106942 : Forces 13 101 11 [1,2,10,8,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x325a924c841c79a2948),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step173479 : Forces 13 101 12 [1,2,0,8,10,0,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173480 : Forces 13 101 12 [1,2,11,8,10,0,7,0,6,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step173481 : Forces 13 101 12 [1,2,0,8,10,11,7,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step173482 : Forces 13 101 12 [1,2,0,8,10,0,7,11,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261592 : Forces 13 101 13 [1,2,0,8,10,0,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261593 : Forces 13 101 13 [1,2,12,8,10,0,7,0,6,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step261594 : Forces 13 101 13 [1,2,0,8,10,12,7,0,6,11,5,4] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step261595 : Forces 13 101 13 [1,2,0,8,10,0,7,12,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173483 : Forces 13 101 12 [1,2,0,8,10,0,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261593⟩, True.intro⟩, True.intro⟩, step261594⟩, True.intro⟩, step261595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106943 : Forces 13 101 11 [1,2,0,8,10,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173480⟩, True.intro⟩, True.intro⟩, step173481⟩, True.intro⟩, step173482⟩, True.intro⟩, step173483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173484 : Forces 13 101 12 [1,2,0,8,0,10,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step261596 : Forces 13 101 13 [1,2,11,8,0,10,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step261597 : Forces 13 101 13 [1,2,11,8,12,10,7,0,6,0,5,4] [] Required := by
  refine collision 0 4 4 6 22 ?_
  decide +kernel

theorem step261598 : Forces 13 101 13 [1,2,11,8,0,10,7,12,6,0,5,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step261599 : Forces 13 101 13 [1,2,11,8,0,10,7,0,6,12,5,4] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step173485 : Forces 13 101 12 [1,2,11,8,0,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261597⟩, True.intro⟩, True.intro⟩, step261598⟩, True.intro⟩, step261599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261600 : Forces 13 101 13 [1,2,0,8,11,10,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261601 : Forces 13 101 13 [1,2,12,8,11,10,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step261602 : Forces 13 101 13 [1,2,0,8,11,10,7,12,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step261603 : Forces 13 101 13 [1,2,0,8,11,10,7,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173486 : Forces 13 101 12 [1,2,0,8,11,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261602⟩, True.intro⟩, step261603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173487 : Forces 13 101 12 [1,2,0,8,0,10,7,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step173488 : Forces 13 101 12 [1,2,0,8,0,10,7,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step106944 : Forces 13 101 11 [1,2,0,8,0,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173485⟩, True.intro⟩, step173486⟩, True.intro⟩, True.intro⟩, step173487⟩, True.intro⟩, step173488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173489 : Forces 13 101 12 [1,2,0,8,0,0,7,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173490 : Forces 13 101 12 [1,2,11,8,0,0,7,10,6,0,5,4] [] Required := by
  refine priced 2 [(1,p 0xb5287962948)] ?_
  decide +kernel

theorem step261604 : Forces 13 101 13 [1,2,0,8,11,0,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261605 : Forces 13 101 13 [1,2,12,8,11,0,7,10,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261606 : Forces 13 101 13 [1,2,0,8,11,12,7,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261607 : Forces 13 101 13 [1,2,0,8,11,0,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173491 : Forces 13 101 12 [1,2,0,8,11,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261605⟩, True.intro⟩, True.intro⟩, step261606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261608 : Forces 13 101 13 [1,2,0,8,0,11,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261609 : Forces 13 101 13 [1,2,12,8,0,11,7,10,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261610 : Forces 13 101 13 [1,2,0,8,12,11,7,10,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261611 : Forces 13 101 13 [1,2,0,8,0,11,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173492 : Forces 13 101 12 [1,2,0,8,0,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261609⟩, True.intro⟩, step261610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173493 : Forces 13 101 12 [1,2,0,8,0,0,7,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106945 : Forces 13 101 11 [1,2,0,8,0,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173490⟩, True.intro⟩, step173491⟩, step173492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173494 : Forces 13 101 12 [1,2,0,8,0,0,7,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step173495 : Forces 13 101 12 [1,2,11,8,0,0,7,0,6,10,5,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step173496 : Forces 13 101 12 [1,2,0,8,11,0,7,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step173497 : Forces 13 101 12 [1,2,0,8,0,11,7,0,6,10,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step173498 : Forces 13 101 12 [1,2,0,8,0,0,7,11,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106946 : Forces 13 101 11 [1,2,0,8,0,0,7,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step173494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173495⟩, True.intro⟩, step173496⟩, step173497⟩, True.intro⟩, step173498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55074 : Forces 13 101 10 [1,2,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106942⟩, True.intro⟩, step106943⟩, step106944⟩, True.intro⟩, step106945⟩, True.intro⟩, step106946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24694 : Forces 13 101 9 [1,2,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55074
  decide +kernel

theorem step106947 : Forces 13 101 11 [1,2,0,0,8,0,7,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step173499 : Forces 13 101 12 [1,2,10,0,8,0,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step173500 : Forces 13 101 12 [1,2,10,11,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step405580 : Forces 13 101 15 [1,2,10,0,8,11,7,0,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405581 : Forces 13 101 15 [1,2,10,14,8,11,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step432826 : Forces 13 101 16 [1,2,10,0,8,11,7,14,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432827 : Forces 13 101 16 [1,2,10,15,8,11,7,14,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step432828 : Forces 13 101 16 [1,2,10,0,8,11,7,14,6,15,5,4] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step405582 : Forces 13 101 15 [1,2,10,0,8,11,7,14,6,0,5,4] [] Required := by
  refine splitGap ?_ step432826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405583 : Forces 13 101 15 [1,2,10,0,8,11,7,0,6,14,5,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step352600 : Forces 13 101 14 [1,2,10,0,8,11,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step405580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405582⟩, True.intro⟩, step405583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261612 : Forces 13 101 13 [1,2,10,0,8,11,7,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352600
  decide +kernel

theorem step173501 : Forces 13 101 12 [1,2,10,0,8,11,7,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step261612
  decide +kernel

theorem step405584 : Forces 13 101 15 [1,2,10,0,8,0,7,11,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step405585 : Forces 13 101 15 [1,2,10,14,8,0,7,11,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step432829 : Forces 13 101 16 [1,2,10,0,8,14,7,11,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444659 : Forces 13 101 17 [1,2,10,15,8,14,7,11,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step444660 : Forces 13 101 17 [1,2,10,15,8,14,7,11,6,16,5,4] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step432830 : Forces 13 101 16 [1,2,10,15,8,14,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step444659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432831 : Forces 13 101 16 [1,2,10,0,8,14,7,11,6,15,5,4] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step405586 : Forces 13 101 15 [1,2,10,0,8,14,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step432829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432832 : Forces 13 101 16 [1,2,10,0,8,0,7,11,6,14,5,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step432833 : Forces 13 101 16 [1,2,10,15,8,0,7,11,6,14,5,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step432834 : Forces 13 101 16 [1,2,10,0,8,15,7,11,6,14,5,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step405587 : Forces 13 101 15 [1,2,10,0,8,0,7,11,6,14,5,4] [] Required := by
  refine splitGap ?_ step432832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432833⟩, True.intro⟩, step432834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352601 : Forces 13 101 14 [1,2,10,0,8,0,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step405584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405585⟩, True.intro⟩, step405586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261613 : Forces 13 101 13 [1,2,10,0,8,0,7,11,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step352601
  decide +kernel

theorem step173502 : Forces 13 101 12 [1,2,10,0,8,0,7,11,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step261613
  decide +kernel

theorem step173503 : Forces 13 101 12 [1,2,10,0,8,0,7,0,6,11,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step106948 : Forces 13 101 11 [1,2,10,0,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173500⟩, True.intro⟩, step173501⟩, True.intro⟩, step173502⟩, True.intro⟩, step173503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173504 : Forces 13 101 12 [1,2,0,10,8,0,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step173505 : Forces 13 101 12 [1,2,11,10,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step173506 : Forces 13 101 12 [1,2,0,10,8,11,7,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step173507 : Forces 13 101 12 [1,2,0,10,8,0,7,11,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261614 : Forces 13 101 13 [1,2,0,10,8,0,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step261615 : Forces 13 101 13 [1,2,12,10,8,0,7,0,6,11,5,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step261616 : Forces 13 101 13 [1,2,0,10,8,12,7,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261617 : Forces 13 101 13 [1,2,0,10,8,0,7,12,6,11,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173508 : Forces 13 101 12 [1,2,0,10,8,0,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261615⟩, True.intro⟩, True.intro⟩, step261616⟩, True.intro⟩, step261617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106949 : Forces 13 101 11 [1,2,0,10,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173505⟩, True.intro⟩, True.intro⟩, step173506⟩, True.intro⟩, step173507⟩, True.intro⟩, step173508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173509 : Forces 13 101 12 [1,2,0,0,8,10,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step261618 : Forces 13 101 13 [1,2,11,0,8,10,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step261619 : Forces 13 101 13 [1,2,11,12,8,10,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261620 : Forces 13 101 13 [1,2,11,0,8,10,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261621 : Forces 13 101 13 [1,2,11,0,8,10,7,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173510 : Forces 13 101 12 [1,2,11,0,8,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261620⟩, True.intro⟩, step261621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261622 : Forces 13 101 13 [1,2,0,11,8,10,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261623 : Forces 13 101 13 [1,2,12,11,8,10,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261624 : Forces 13 101 13 [1,2,0,11,8,10,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261625 : Forces 13 101 13 [1,2,0,11,8,10,7,0,6,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step173511 : Forces 13 101 12 [1,2,0,11,8,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261624⟩, True.intro⟩, step261625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173512 : Forces 13 101 12 [1,2,0,0,8,10,7,11,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step173513 : Forces 13 101 12 [1,2,0,0,8,10,7,0,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step106950 : Forces 13 101 11 [1,2,0,0,8,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173510⟩, step173511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173512⟩, True.intro⟩, step173513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173514 : Forces 13 101 12 [1,2,0,0,8,0,7,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step261626 : Forces 13 101 13 [1,2,11,0,8,0,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step261627 : Forces 13 101 13 [1,2,11,12,8,0,7,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step432835 : Forces 13 101 16 [1,2,11,0,8,12,7,10,6,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432836 : Forces 13 101 16 [1,2,11,15,8,12,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step432837 : Forces 13 101 16 [1,2,11,0,8,12,7,10,6,15,5,4] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step405588 : Forces 13 101 15 [1,2,11,0,8,12,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step432835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352602 : Forces 13 101 14 [1,2,11,0,8,12,7,10,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step405588
  decide +kernel

theorem step261628 : Forces 13 101 13 [1,2,11,0,8,12,7,10,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step352602
  decide +kernel

theorem step261629 : Forces 13 101 13 [1,2,11,0,8,0,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173515 : Forces 13 101 12 [1,2,11,0,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261627⟩, True.intro⟩, step261628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261630 : Forces 13 101 13 [1,2,0,11,8,0,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261631 : Forces 13 101 13 [1,2,12,11,8,0,7,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step261632 : Forces 13 101 13 [1,2,0,11,8,12,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step261633 : Forces 13 101 13 [1,2,0,11,8,0,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173516 : Forces 13 101 12 [1,2,0,11,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261631⟩, True.intro⟩, True.intro⟩, step261632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261634 : Forces 13 101 13 [1,2,0,0,8,11,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step352603 : Forces 13 101 14 [1,2,12,0,8,11,7,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step352604 : Forces 13 101 14 [1,2,12,13,8,11,7,10,6,0,5,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step352605 : Forces 13 101 14 [1,2,12,0,8,11,7,10,6,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step261635 : Forces 13 101 13 [1,2,12,0,8,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352606 : Forces 13 101 14 [1,2,0,12,8,11,7,10,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352607 : Forces 13 101 14 [1,2,13,12,8,11,7,10,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352608 : Forces 13 101 14 [1,2,0,12,8,11,7,10,6,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step261636 : Forces 13 101 13 [1,2,0,12,8,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step352606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261637 : Forces 13 101 13 [1,2,0,0,8,11,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173517 : Forces 13 101 12 [1,2,0,0,8,11,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261635⟩, step261636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173518 : Forces 13 101 12 [1,2,0,0,8,0,7,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106951 : Forces 13 101 11 [1,2,0,0,8,0,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173515⟩, step173516⟩, True.intro⟩, step173517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173519 : Forces 13 101 12 [1,2,0,0,8,0,7,0,6,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step173520 : Forces 13 101 12 [1,2,11,0,8,0,7,0,6,10,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step173521 : Forces 13 101 12 [1,2,0,11,8,0,7,0,6,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step173522 : Forces 13 101 12 [1,2,0,0,8,11,7,0,6,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step173523 : Forces 13 101 12 [1,2,0,0,8,0,7,11,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106952 : Forces 13 101 11 [1,2,0,0,8,0,7,0,6,10,5,4] [] Required := by
  refine splitGap ?_ step173519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173520⟩, step173521⟩, True.intro⟩, step173522⟩, True.intro⟩, step173523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55075 : Forces 13 101 10 [1,2,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106948⟩, step106949⟩, True.intro⟩, step106950⟩, True.intro⟩, step106951⟩, True.intro⟩, step106952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24695 : Forces 13 101 9 [1,2,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55075
  decide +kernel

theorem step106953 : Forces 13 101 11 [1,2,0,0,0,8,7,0,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step106954 : Forces 13 101 11 [1,2,10,0,0,8,7,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step173524 : Forces 13 101 12 [1,2,0,10,0,8,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step261638 : Forces 13 101 13 [1,2,11,10,0,8,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step261639 : Forces 13 101 13 [1,2,11,10,12,8,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step261640 : Forces 13 101 13 [1,2,11,10,0,8,7,12,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step261641 : Forces 13 101 13 [1,2,11,10,0,8,7,0,6,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step173525 : Forces 13 101 12 [1,2,11,10,0,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261639⟩, True.intro⟩, True.intro⟩, step261640⟩, True.intro⟩, step261641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261642 : Forces 13 101 13 [1,2,0,10,11,8,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261643 : Forces 13 101 13 [1,2,12,10,11,8,7,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261644 : Forces 13 101 13 [1,2,0,10,11,8,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261645 : Forces 13 101 13 [1,2,0,10,11,8,7,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173526 : Forces 13 101 12 [1,2,0,10,11,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261644⟩, True.intro⟩, step261645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261646 : Forces 13 101 13 [1,2,0,10,0,8,7,11,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261647 : Forces 13 101 13 [1,2,12,10,0,8,7,11,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step352609 : Forces 13 101 14 [1,2,0,10,12,8,7,11,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352610 : Forces 13 101 14 [1,2,13,10,12,8,7,11,6,0,5,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step352611 : Forces 13 101 14 [1,2,0,10,12,8,7,11,6,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step261648 : Forces 13 101 13 [1,2,0,10,12,8,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step352609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261649 : Forces 13 101 13 [1,2,0,10,0,8,7,11,6,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step173527 : Forces 13 101 12 [1,2,0,10,0,8,7,11,6,0,5,4] [] Required := by
  refine splitGap ?_ step261646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261647⟩, True.intro⟩, step261648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261650 : Forces 13 101 13 [1,2,0,10,0,8,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step261651 : Forces 13 101 13 [1,2,12,10,0,8,7,0,6,11,5,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step261652 : Forces 13 101 13 [1,2,0,10,12,8,7,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step261653 : Forces 13 101 13 [1,2,0,10,0,8,7,12,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step173528 : Forces 13 101 12 [1,2,0,10,0,8,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261651⟩, True.intro⟩, step261652⟩, True.intro⟩, True.intro⟩, step261653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106955 : Forces 13 101 11 [1,2,0,10,0,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173525⟩, True.intro⟩, step173526⟩, True.intro⟩, True.intro⟩, step173527⟩, True.intro⟩, step173528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173529 : Forces 13 101 12 [1,2,0,0,10,8,7,0,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step261654 : Forces 13 101 13 [1,2,11,0,10,8,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step261655 : Forces 13 101 13 [1,2,11,12,10,8,7,0,6,0,5,4] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step261656 : Forces 13 101 13 [1,2,11,0,10,8,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261657 : Forces 13 101 13 [1,2,11,0,10,8,7,0,6,12,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173530 : Forces 13 101 12 [1,2,11,0,10,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261656⟩, True.intro⟩, step261657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261658 : Forces 13 101 13 [1,2,0,11,10,8,7,0,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step261659 : Forces 13 101 13 [1,2,12,11,10,8,7,0,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261660 : Forces 13 101 13 [1,2,0,11,10,8,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261661 : Forces 13 101 13 [1,2,0,11,10,8,7,0,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173531 : Forces 13 101 12 [1,2,0,11,10,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step261658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261660⟩, True.intro⟩, step261661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173532 : Forces 13 101 12 [1,2,0,0,10,8,7,11,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step261662 : Forces 13 101 13 [1,2,0,0,10,8,7,0,6,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step261663 : Forces 13 101 13 [1,2,12,0,10,8,7,0,6,11,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261664 : Forces 13 101 13 [1,2,0,12,10,8,7,0,6,11,5,4] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step261665 : Forces 13 101 13 [1,2,0,0,10,8,7,12,6,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step173533 : Forces 13 101 12 [1,2,0,0,10,8,7,0,6,11,5,4] [] Required := by
  refine splitGap ?_ step261662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261663⟩, step261664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106956 : Forces 13 101 11 [1,2,0,0,10,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173530⟩, step173531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173532⟩, True.intro⟩, step173533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173534 : Forces 13 101 12 [1,2,0,0,0,8,7,10,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173535 : Forces 13 101 12 [1,2,11,0,0,8,7,10,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step261666 : Forces 13 101 13 [1,2,0,11,0,8,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261667 : Forces 13 101 13 [1,2,12,11,0,8,7,10,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step261668 : Forces 13 101 13 [1,2,0,11,12,8,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261669 : Forces 13 101 13 [1,2,0,11,0,8,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173536 : Forces 13 101 12 [1,2,0,11,0,8,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261667⟩, True.intro⟩, step261668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261670 : Forces 13 101 13 [1,2,0,0,11,8,7,10,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261671 : Forces 13 101 13 [1,2,12,0,11,8,7,10,6,0,5,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step261672 : Forces 13 101 13 [1,2,0,12,11,8,7,10,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261673 : Forces 13 101 13 [1,2,0,0,11,8,7,10,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173537 : Forces 13 101 12 [1,2,0,0,11,8,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step261670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261671⟩, step261672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173538 : Forces 13 101 12 [1,2,0,0,0,8,7,10,6,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106957 : Forces 13 101 11 [1,2,0,0,0,8,7,10,6,0,5,4] [] Required := by
  refine splitGap ?_ step173534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173535⟩, step173536⟩, step173537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106958 : Forces 13 101 11 [1,2,0,0,0,8,7,0,6,10,5,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step55076 : Forces 13 101 10 [1,2,0,0,0,8,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step106953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106954⟩, step106955⟩, step106956⟩, True.intro⟩, True.intro⟩, step106957⟩, True.intro⟩, step106958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24696 : Forces 13 101 9 [1,2,0,0,0,8,7,0,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55076
  decide +kernel

theorem step106959 : Forces 13 101 11 [1,2,0,0,0,0,7,8,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step106960 : Forces 13 101 11 [1,2,10,0,0,0,7,8,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step173539 : Forces 13 101 12 [1,2,0,10,0,0,7,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173540 : Forces 13 101 12 [1,2,11,10,0,0,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step173541 : Forces 13 101 12 [1,2,0,10,11,0,7,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step261674 : Forces 13 101 13 [1,2,0,10,0,11,7,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261675 : Forces 13 101 13 [1,2,12,10,0,11,7,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352612 : Forces 13 101 14 [1,2,0,10,12,11,7,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352613 : Forces 13 101 14 [1,2,13,10,12,11,7,8,6,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step352614 : Forces 13 101 14 [1,2,0,10,12,11,7,8,6,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step261676 : Forces 13 101 13 [1,2,0,10,12,11,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261677 : Forces 13 101 13 [1,2,0,10,0,11,7,8,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173542 : Forces 13 101 12 [1,2,0,10,0,11,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261675⟩, True.intro⟩, step261676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173543 : Forces 13 101 12 [1,2,0,10,0,0,7,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106961 : Forces 13 101 11 [1,2,0,10,0,0,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173540⟩, True.intro⟩, step173541⟩, step173542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173544 : Forces 13 101 12 [1,2,0,0,10,0,7,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173545 : Forces 13 101 12 [1,2,11,0,10,0,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step173546 : Forces 13 101 12 [1,2,0,11,10,0,7,8,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step173547 : Forces 13 101 12 [1,2,0,0,10,11,7,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173548 : Forces 13 101 12 [1,2,0,0,10,0,7,8,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106962 : Forces 13 101 11 [1,2,0,0,10,0,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173545⟩, step173546⟩, True.intro⟩, step173547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173549 : Forces 13 101 12 [1,2,0,0,0,10,7,8,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173550 : Forces 13 101 12 [1,2,11,0,0,10,7,8,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261678 : Forces 13 101 13 [1,2,0,11,0,10,7,8,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261679 : Forces 13 101 13 [1,2,12,11,0,10,7,8,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352615 : Forces 13 101 14 [1,2,0,11,12,10,7,8,6,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352616 : Forces 13 101 14 [1,2,13,11,12,10,7,8,6,0,5,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step352617 : Forces 13 101 14 [1,2,0,11,12,10,7,8,6,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step261680 : Forces 13 101 13 [1,2,0,11,12,10,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step352615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261681 : Forces 13 101 13 [1,2,0,11,0,10,7,8,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173551 : Forces 13 101 12 [1,2,0,11,0,10,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step261678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261679⟩, True.intro⟩, step261680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173552 : Forces 13 101 12 [1,2,0,0,11,10,7,8,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173553 : Forces 13 101 12 [1,2,0,0,0,10,7,8,6,11,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step106963 : Forces 13 101 11 [1,2,0,0,0,10,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step173549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173550⟩, step173551⟩, step173552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106964 : Forces 13 101 11 [1,2,0,0,0,0,7,8,6,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step55077 : Forces 13 101 10 [1,2,0,0,0,0,7,8,6,0,5,4] [] Required := by
  refine splitGap ?_ step106959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106960⟩, step106961⟩, step106962⟩, step106963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24697 : Forces 13 101 9 [1,2,0,0,0,0,7,8,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55077
  decide +kernel

theorem step24698 : Forces 13 101 9 [1,2,0,0,0,0,7,0,6,8,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11082 : Forces 13 101 8 [1,2,0,0,0,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step24692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24693⟩, step24694⟩, step24695⟩, step24696⟩, True.intro⟩, step24697⟩, True.intro⟩, step24698⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
