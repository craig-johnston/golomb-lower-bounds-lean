import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81025 : Forces 13 101 10 [1,0,7,0,0,0,3,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step219441 : Forces 13 101 12 [1,9,7,0,0,0,3,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step219442 : Forces 13 101 12 [1,9,7,11,0,0,3,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x32992940949c8962948)] ?_
  decide +kernel

theorem step312519 : Forces 13 101 13 [1,9,7,0,11,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383402 : Forces 13 101 14 [1,9,7,12,11,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383403 : Forces 13 101 14 [1,9,7,12,11,13,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step421722 : Forces 13 101 15 [1,9,7,12,11,0,3,5,13,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step421723 : Forces 13 101 15 [1,9,7,12,11,14,3,5,13,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step421724 : Forces 13 101 15 [1,9,7,12,11,0,3,5,13,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step383404 : Forces 13 101 14 [1,9,7,12,11,0,3,5,13,0,4,2] [] Required := by
  refine splitGap ?_ step421722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383405 : Forces 13 101 14 [1,9,7,12,11,0,3,5,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step312520 : Forces 13 101 13 [1,9,7,12,11,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383403⟩, True.intro⟩, True.intro⟩, step383404⟩, step383405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312521 : Forces 13 101 13 [1,9,7,0,11,12,3,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step312522 : Forces 13 101 13 [1,9,7,0,11,0,3,5,12,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step312523 : Forces 13 101 13 [1,9,7,0,11,0,3,5,0,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step219443 : Forces 13 101 12 [1,9,7,0,11,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312520⟩, True.intro⟩, step312521⟩, True.intro⟩, True.intro⟩, step312522⟩, step312523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219444 : Forces 13 101 12 [1,9,7,0,0,11,3,5,0,0,4,2] [] Required := by
  refine priced 10000 [(1667,p 0x653252812938f2c420c2104),(1666,p 0x32992940949c5922106)] ?_
  decide +kernel

theorem step219445 : Forces 13 101 12 [1,9,7,0,0,0,3,5,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step219446 : Forces 13 101 12 [1,9,7,0,0,0,3,5,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step141640 : Forces 13 101 11 [1,9,7,0,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step219441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219442⟩, step219443⟩, step219444⟩, True.intro⟩, True.intro⟩, step219445⟩, step219446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81026 : Forces 13 101 10 [1,9,7,0,0,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141640
  decide +kernel

theorem step141641 : Forces 13 101 11 [1,0,7,9,0,0,3,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step312524 : Forces 13 101 13 [1,10,7,9,0,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step383406 : Forces 13 101 14 [1,10,7,9,12,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383407 : Forces 13 101 14 [1,10,7,9,12,13,3,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step383408 : Forces 13 101 14 [1,10,7,9,12,0,3,5,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step383409 : Forces 13 101 14 [1,10,7,9,12,0,3,5,0,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step312525 : Forces 13 101 13 [1,10,7,9,12,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383407⟩, True.intro⟩, True.intro⟩, step383408⟩, step383409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312526 : Forces 13 101 13 [1,10,7,9,0,12,3,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xcaa4a5025271e2948)] ?_
  decide +kernel

theorem step312527 : Forces 13 101 13 [1,10,7,9,0,0,3,5,12,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step312528 : Forces 13 101 13 [1,10,7,9,0,0,3,5,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219447 : Forces 13 101 12 [1,10,7,9,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312525⟩, step312526⟩, True.intro⟩, True.intro⟩, step312527⟩, step312528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141642 : Forces 13 101 11 [1,10,7,9,0,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219447
  decide +kernel

theorem step141643 : Forces 13 101 11 [1,0,7,9,10,0,3,5,0,0,4,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step141644 : Forces 13 101 11 [1,0,7,9,0,10,3,5,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0624e292626414820a3162882),(1,p 0x653252812938d14a4121882),(1,p 0x653252812938d14a40e1882),(1,p 0x32992940d14a40e1882),(1,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step141645 : Forces 13 101 11 [1,0,7,9,0,0,3,5,10,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51caa641481ca3162882),(1,p 0x19314918a40c51c9a2394814a3122082)] ?_
  decide +kernel

theorem step141646 : Forces 13 101 11 [1,0,7,9,0,0,3,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step81027 : Forces 13 101 10 [1,0,7,9,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step141641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141642⟩, True.intro⟩, True.intro⟩, step141643⟩, step141644⟩, True.intro⟩, True.intro⟩, step141645⟩, step141646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141647 : Forces 13 101 11 [1,0,7,0,9,0,3,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step312529 : Forces 13 101 13 [1,10,7,0,9,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383410 : Forces 13 101 14 [1,10,7,12,9,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383411 : Forces 13 101 14 [1,10,7,12,9,13,3,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step383412 : Forces 13 101 14 [1,10,7,12,9,0,3,5,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step383413 : Forces 13 101 14 [1,10,7,12,9,0,3,5,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step312530 : Forces 13 101 13 [1,10,7,12,9,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383411⟩, True.intro⟩, True.intro⟩, step383412⟩, step383413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312531 : Forces 13 101 13 [1,10,7,0,9,12,3,5,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step312532 : Forces 13 101 13 [1,10,7,0,9,0,3,5,12,0,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step312533 : Forces 13 101 13 [1,10,7,0,9,0,3,5,0,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219448 : Forces 13 101 12 [1,10,7,0,9,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312530⟩, True.intro⟩, step312531⟩, True.intro⟩, True.intro⟩, step312532⟩, step312533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141648 : Forces 13 101 11 [1,10,7,0,9,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219448
  decide +kernel

theorem step219449 : Forces 13 101 12 [1,0,7,10,9,0,3,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step219450 : Forces 13 101 12 [1,11,7,10,9,0,3,5,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step219451 : Forces 13 101 12 [1,0,7,10,9,11,3,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step219452 : Forces 13 101 12 [1,0,7,10,9,0,3,5,11,0,4,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step219453 : Forces 13 101 12 [1,0,7,10,9,0,3,5,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step141649 : Forces 13 101 11 [1,0,7,10,9,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step219449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219451⟩, True.intro⟩, True.intro⟩, step219452⟩, step219453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141650 : Forces 13 101 11 [1,0,7,0,9,10,3,5,0,0,4,2] [] Required := by
  refine priced 9996 [(145,p 0x1964c4a0624e31261892932483224082),(72,p 0x1964c4a0624e31261292932483224082),(145,p 0x1964c4a0624e312612929320831a3082),(1377,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step141651 : Forces 13 101 11 [1,0,7,0,9,0,3,5,10,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51ca9262912083162882),(1,p 0x19314918a40c51c890628b1483162882)] ?_
  decide +kernel

theorem step219454 : Forces 13 101 12 [1,0,7,0,9,0,3,5,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step383414 : Forces 13 101 14 [1,11,7,0,9,0,3,5,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step440043 : Forces 13 101 16 [1,11,7,13,9,0,3,5,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step440044 : Forces 13 101 16 [1,11,7,13,9,15,3,5,0,10,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step440045 : Forces 13 101 16 [1,11,7,13,9,0,3,5,15,10,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step421725 : Forces 13 101 15 [1,11,7,13,9,0,3,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step440043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440044⟩, True.intro⟩, True.intro⟩, step440045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383415 : Forces 13 101 14 [1,11,7,13,9,0,3,5,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step421725
  decide +kernel

theorem step383416 : Forces 13 101 14 [1,11,7,0,9,13,3,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step383417 : Forces 13 101 14 [1,11,7,0,9,0,3,5,13,10,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step312534 : Forces 13 101 13 [1,11,7,0,9,0,3,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step383414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383415⟩, True.intro⟩, step383416⟩, True.intro⟩, True.intro⟩, step383417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219455 : Forces 13 101 12 [1,11,7,0,9,0,3,5,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step312534
  decide +kernel

theorem step219456 : Forces 13 101 12 [1,0,7,11,9,0,3,5,0,10,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219457 : Forces 13 101 12 [1,0,7,0,9,11,3,5,0,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step219458 : Forces 13 101 12 [1,0,7,0,9,0,3,5,11,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step141652 : Forces 13 101 11 [1,0,7,0,9,0,3,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step219454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219455⟩, True.intro⟩, step219456⟩, True.intro⟩, step219457⟩, True.intro⟩, True.intro⟩, step219458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81028 : Forces 13 101 10 [1,0,7,0,9,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step141647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141648⟩, True.intro⟩, step141649⟩, True.intro⟩, step141650⟩, True.intro⟩, True.intro⟩, step141651⟩, step141652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81029 : Forces 13 101 10 [1,0,7,0,0,9,3,5,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x32c98940c49c624c55320831e3882),(252,p 0x32c98940c49c624c4d120831a3082),(1263,p 0xca64a5034910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step81030 : Forces 13 101 10 [1,0,7,0,0,0,3,5,9,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf1883162882),(513,p 0x14a5112c910830e1882),(256,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step141653 : Forces 13 101 11 [1,0,7,0,0,0,3,5,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step141654 : Forces 13 101 11 [1,10,7,0,0,0,3,5,0,9,4,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c9a278a41852082902),(1333,p 0x2529225922106),(667,p 0x162108)] ?_
  decide +kernel

theorem step141655 : Forces 13 101 11 [1,0,7,10,0,0,3,5,0,9,4,2] [] Required := by
  refine priced 5001 [(265,p 0xc98940c49c9a241481ca3162882),(76,p 0xc98940c49c9a2394814a3162882),(227,p 0x4a523cb14a40e1882),(341,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step219459 : Forces 13 101 12 [1,0,7,0,10,0,3,5,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step421726 : Forces 13 101 15 [1,11,7,0,10,0,3,5,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447560 : Forces 13 101 17 [1,11,7,14,10,0,3,5,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447561 : Forces 13 101 17 [1,11,7,14,10,16,3,5,0,9,4,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step447562 : Forces 13 101 17 [1,11,7,14,10,0,3,5,16,9,4,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step440046 : Forces 13 101 16 [1,11,7,14,10,0,3,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step447560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447561⟩, True.intro⟩, True.intro⟩, step447562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421727 : Forces 13 101 15 [1,11,7,14,10,0,3,5,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step440046
  decide +kernel

theorem step421728 : Forces 13 101 15 [1,11,7,0,10,14,3,5,0,9,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step421729 : Forces 13 101 15 [1,11,7,0,10,0,3,5,14,9,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step383418 : Forces 13 101 14 [1,11,7,0,10,0,3,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step421726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421727⟩, True.intro⟩, step421728⟩, True.intro⟩, True.intro⟩, step421729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312535 : Forces 13 101 13 [1,11,7,0,10,0,3,5,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step383418
  decide +kernel

theorem step219460 : Forces 13 101 12 [1,11,7,0,10,0,3,5,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step312535
  decide +kernel

theorem step219461 : Forces 13 101 12 [1,0,7,11,10,0,3,5,0,9,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219462 : Forces 13 101 12 [1,0,7,0,10,11,3,5,0,9,4,2] [] Required := by
  refine priced 9998 [(571,p 0x64c4a0624e29261292911c83162882),(1286,p 0x12948910830e1882),(143,p 0x25290a1082)] ?_
  decide +kernel

theorem step219463 : Forces 13 101 12 [1,0,7,0,10,0,3,5,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step141656 : Forces 13 101 11 [1,0,7,0,10,0,3,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step219459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219460⟩, True.intro⟩, step219461⟩, True.intro⟩, step219462⟩, True.intro⟩, True.intro⟩, step219463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141657 : Forces 13 101 11 [1,0,7,0,0,10,3,5,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step141658 : Forces 13 101 11 [1,0,7,0,0,0,3,5,10,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step81031 : Forces 13 101 10 [1,0,7,0,0,0,3,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step141653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141654⟩, True.intro⟩, step141655⟩, step141656⟩, step141657⟩, True.intro⟩, True.intro⟩, step141658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38662 : Forces 13 101 9 [1,0,7,0,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step81025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81026⟩, True.intro⟩, step81027⟩, step81028⟩, step81029⟩, True.intro⟩, True.intro⟩, step81030⟩, step81031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17380 : Forces 13 101 8 [1,0,7,0,0,0,3,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step38662
  decide +kernel

theorem step81032 : Forces 13 101 10 [1,0,0,7,0,0,3,5,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step219464 : Forces 13 101 12 [1,9,0,7,0,0,3,5,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step312536 : Forces 13 101 13 [1,9,11,7,0,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step383419 : Forces 13 101 14 [1,9,11,7,12,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383420 : Forces 13 101 14 [1,9,11,7,12,13,3,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step383421 : Forces 13 101 14 [1,9,11,7,12,0,3,5,13,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step383422 : Forces 13 101 14 [1,9,11,7,12,0,3,5,0,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step312537 : Forces 13 101 13 [1,9,11,7,12,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383420⟩, True.intro⟩, True.intro⟩, step383421⟩, step383422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312538 : Forces 13 101 13 [1,9,11,7,0,12,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step312539 : Forces 13 101 13 [1,9,11,7,0,0,3,5,12,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step312540 : Forces 13 101 13 [1,9,11,7,0,0,3,5,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step219465 : Forces 13 101 12 [1,9,11,7,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312537⟩, step312538⟩, True.intro⟩, True.intro⟩, step312539⟩, step312540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312541 : Forces 13 101 13 [1,9,0,7,11,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383423 : Forces 13 101 14 [1,9,12,7,11,0,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383424 : Forces 13 101 14 [1,9,12,7,11,13,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383425 : Forces 13 101 14 [1,9,12,7,11,0,3,5,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step383426 : Forces 13 101 14 [1,9,12,7,11,0,3,5,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step312542 : Forces 13 101 13 [1,9,12,7,11,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383424⟩, True.intro⟩, True.intro⟩, step383425⟩, step383426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383427 : Forces 13 101 14 [1,9,0,7,11,12,3,5,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383428 : Forces 13 101 14 [1,9,13,7,11,12,3,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step383429 : Forces 13 101 14 [1,9,0,7,11,12,3,5,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step421730 : Forces 13 101 15 [1,9,0,7,11,12,3,5,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421731 : Forces 13 101 15 [1,9,14,7,11,12,3,5,0,13,4,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step421732 : Forces 13 101 15 [1,9,0,7,11,12,3,5,14,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step383430 : Forces 13 101 14 [1,9,0,7,11,12,3,5,0,13,4,2] [] Required := by
  refine splitGap ?_ step421730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312543 : Forces 13 101 13 [1,9,0,7,11,12,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step383427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383429⟩, step383430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312544 : Forces 13 101 13 [1,9,0,7,11,0,3,5,12,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2)] ?_
  decide +kernel

theorem step312545 : Forces 13 101 13 [1,9,0,7,11,0,3,5,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step219466 : Forces 13 101 12 [1,9,0,7,11,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312542⟩, True.intro⟩, True.intro⟩, step312543⟩, True.intro⟩, True.intro⟩, step312544⟩, step312545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312546 : Forces 13 101 13 [1,9,0,7,0,11,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step312547 : Forces 13 101 13 [1,9,12,7,0,11,3,5,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step312548 : Forces 13 101 13 [1,9,0,7,12,11,3,5,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step312549 : Forces 13 101 13 [1,9,0,7,0,11,3,5,12,0,4,2] [] Required := by
  refine priced 10004 [(270,p 0xc98a48c520628e29462641483c518828c2),(271,p 0x64c524629031472641483c518828c2),(270,p 0x64c524629031472241482c418820c2)] ?_
  decide +kernel

theorem step383431 : Forces 13 101 14 [1,9,0,7,0,11,3,5,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step440047 : Forces 13 101 16 [1,9,13,7,0,11,3,5,0,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step440048 : Forces 13 101 16 [1,9,13,7,15,11,3,5,0,12,4,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step440049 : Forces 13 101 16 [1,9,13,7,0,11,3,5,15,12,4,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step421733 : Forces 13 101 15 [1,9,13,7,0,11,3,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step440047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383432 : Forces 13 101 14 [1,9,13,7,0,11,3,5,0,12,4,2] [] Required := by
  refine advance 5 7 ?_ step421733
  decide +kernel

theorem step383433 : Forces 13 101 14 [1,9,0,7,13,11,3,5,0,12,4,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c4a4c34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step383434 : Forces 13 101 14 [1,9,0,7,0,11,3,5,13,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step312550 : Forces 13 101 13 [1,9,0,7,0,11,3,5,0,12,4,2] [] Required := by
  refine splitGap ?_ step383431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383432⟩, True.intro⟩, step383433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219467 : Forces 13 101 12 [1,9,0,7,0,11,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312547⟩, True.intro⟩, step312548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312549⟩, step312550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219468 : Forces 13 101 12 [1,9,0,7,0,0,3,5,11,0,4,2] [] Required := by
  refine priced 10001 [(233,p 0x19314918a40c51caa641483c518828c2),(348,p 0x19314918a40c51c9a641483c518828c2),(233,p 0x19314918a40c51c9a239482c418820c2)] ?_
  decide +kernel

theorem step312551 : Forces 13 101 13 [1,9,0,7,0,0,3,5,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step383435 : Forces 13 101 14 [1,9,12,7,0,0,3,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4d11ca40a51852882942),(1,p 0xc92940949c89e3148),(1,p 0x4c94a079a2948)] ?_
  decide +kernel

theorem step421734 : Forces 13 101 15 [1,9,12,7,13,0,3,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421735 : Forces 13 101 15 [1,9,12,7,13,14,3,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421736 : Forces 13 101 15 [1,9,12,7,13,0,3,5,14,11,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step383436 : Forces 13 101 14 [1,9,12,7,13,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step421734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421735⟩, True.intro⟩, True.intro⟩, step421736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383437 : Forces 13 101 14 [1,9,12,7,0,13,3,5,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step383438 : Forces 13 101 14 [1,9,12,7,0,0,3,5,13,11,4,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step312552 : Forces 13 101 13 [1,9,12,7,0,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step383435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383436⟩, step383437⟩, True.intro⟩, True.intro⟩, step383438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383439 : Forces 13 101 14 [1,9,0,7,12,0,3,5,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421737 : Forces 13 101 15 [1,9,13,7,12,0,3,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421738 : Forces 13 101 15 [1,9,13,7,12,14,3,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421739 : Forces 13 101 15 [1,9,13,7,12,0,3,5,14,11,4,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step383440 : Forces 13 101 14 [1,9,13,7,12,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step421737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421738⟩, True.intro⟩, True.intro⟩, step421739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421740 : Forces 13 101 15 [1,9,0,7,12,13,3,5,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421741 : Forces 13 101 15 [1,9,14,7,12,13,3,5,0,11,4,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step421742 : Forces 13 101 15 [1,9,0,7,12,13,3,5,14,11,4,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step383441 : Forces 13 101 14 [1,9,0,7,12,13,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step421740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383442 : Forces 13 101 14 [1,9,0,7,12,0,3,5,13,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step312553 : Forces 13 101 13 [1,9,0,7,12,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step383439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383440⟩, True.intro⟩, True.intro⟩, step383441⟩, True.intro⟩, True.intro⟩, step383442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312554 : Forces 13 101 13 [1,9,0,7,0,12,3,5,0,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step312555 : Forces 13 101 13 [1,9,0,7,0,0,3,5,12,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step219469 : Forces 13 101 12 [1,9,0,7,0,0,3,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step312551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312552⟩, True.intro⟩, step312553⟩, step312554⟩, True.intro⟩, True.intro⟩, step312555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141659 : Forces 13 101 11 [1,9,0,7,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step219464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219465⟩, True.intro⟩, step219466⟩, step219467⟩, True.intro⟩, True.intro⟩, step219468⟩, step219469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81033 : Forces 13 101 10 [1,9,0,7,0,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141659
  decide +kernel

theorem step141660 : Forces 13 101 11 [1,0,9,7,0,0,3,5,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step312556 : Forces 13 101 13 [1,10,9,7,0,0,3,5,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step312557 : Forces 13 101 13 [1,10,9,7,12,0,3,5,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step312558 : Forces 13 101 13 [1,10,9,7,0,12,3,5,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step312559 : Forces 13 101 13 [1,10,9,7,0,0,3,5,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step312560 : Forces 13 101 13 [1,10,9,7,0,0,3,5,0,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step219470 : Forces 13 101 12 [1,10,9,7,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step312556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312557⟩, step312558⟩, True.intro⟩, True.intro⟩, step312559⟩, step312560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141661 : Forces 13 101 11 [1,10,9,7,0,0,3,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219470
  decide +kernel

theorem step141662 : Forces 13 101 11 [1,0,9,7,10,0,3,5,0,0,4,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step141663 : Forces 13 101 11 [1,0,9,7,0,10,3,5,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0624e292626414820a3162882),(1,p 0x653252812938d14a4121882),(1,p 0x653252812938d14a40e1882),(1,p 0x32992940d14a40e1882),(1,p 0xca64a5014a50e1882)] ?_
  decide +kernel

theorem step141664 : Forces 13 101 11 [1,0,9,7,0,0,3,5,10,0,4,2] [] Required := by
  refine priced 51 [(3,p 0x19314918a40c51caa641481ca3162882),(1,p 0x19314918a40c51c9a2394814a3122082)] ?_
  decide +kernel

theorem step141665 : Forces 13 101 11 [1,0,9,7,0,0,3,5,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step81034 : Forces 13 101 10 [1,0,9,7,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step141660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141661⟩, True.intro⟩, True.intro⟩, step141662⟩, step141663⟩, True.intro⟩, True.intro⟩, step141664⟩, step141665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81035 : Forces 13 101 10 [1,0,0,7,9,0,3,5,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x32c98940c49c99062883107962882),(179,p 0x32a92940949c89062873105922082),(714,p 0xa52838a1082)] ?_
  decide +kernel

theorem step81036 : Forces 13 101 10 [1,0,0,7,0,9,3,5,0,0,4,2] [] Required := by
  refine priced 9999 [(208,p 0x32c98940c49c624c4c929089e3882),(417,p 0x32c98940c49c524c4c82907962882),(1458,p 0xa52838a1082),(625,p 0x38a1082)] ?_
  decide +kernel

theorem step81037 : Forces 13 101 10 [1,0,0,7,0,0,3,5,9,0,4,2] [] Required := by
  refine priced 9998 [(38,p 0x326292314818a3994c82907962882),(616,p 0x326292314818a3954c82907962882),(38,p 0x326292314818a3954c82905962882),(39,p 0x326292314818a3913452905962882),(38,p 0x326292314818a3913452905922082)] ?_
  decide +kernel

theorem step81038 : Forces 13 101 10 [1,0,0,7,0,0,3,5,0,9,4,2] [] Required := by
  refine priced 10004 [(667,p 0x1931281893934482906962882),(1333,p 0x4a523c529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step38663 : Forces 13 101 9 [1,0,0,7,0,0,3,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step81032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step81033⟩, step81034⟩, True.intro⟩, step81035⟩, step81036⟩, True.intro⟩, True.intro⟩, step81037⟩, step81038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17381 : Forces 13 101 8 [1,0,0,7,0,0,3,5,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step38663
  decide +kernel

end Pure13L101
