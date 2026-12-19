import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5976 : Forces 13 101 7 [1,0,5,0,0,0,0,2,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step5977 : Forces 13 101 7 [1,6,5,0,0,0,0,2,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5978 : Forces 13 101 7 [1,0,5,6,0,0,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(98,p 0x659312832ba2414820a31a3082),(98,p 0x6593128329a2414818a3162882),(196,p 0x6593128268a2314818a3122082),(981,p 0x65529282689a314814a3122082),(196,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step28344 : Forces 13 101 9 [1,0,5,0,6,0,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step113384 : Forces 13 101 11 [1,8,5,0,6,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step113385 : Forces 13 101 11 [1,8,5,10,6,0,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step181127 : Forces 13 101 12 [1,8,5,0,6,10,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step181128 : Forces 13 101 12 [1,8,5,11,6,10,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step181129 : Forces 13 101 12 [1,8,5,0,6,10,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step181130 : Forces 13 101 12 [1,8,5,0,6,10,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181131 : Forces 13 101 12 [1,8,5,0,6,10,0,2,0,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step113386 : Forces 13 101 11 [1,8,5,0,6,10,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181128⟩, True.intro⟩, True.intro⟩, step181129⟩, True.intro⟩, step181130⟩, step181131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181132 : Forces 13 101 12 [1,8,5,0,6,0,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step181133 : Forces 13 101 12 [1,8,5,11,6,0,10,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step181134 : Forces 13 101 12 [1,8,5,0,6,11,10,2,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x6532528162106),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step181135 : Forces 13 101 12 [1,8,5,0,6,0,10,2,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181136 : Forces 13 101 12 [1,8,5,0,6,0,10,2,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x99294063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step113387 : Forces 13 101 11 [1,8,5,0,6,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181133⟩, True.intro⟩, step181134⟩, True.intro⟩, True.intro⟩, step181135⟩, step181136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113388 : Forces 13 101 11 [1,8,5,0,6,0,0,2,10,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c831468a41852082902),(527,p 0x19314918a4134c831468a41852082902),(526,p 0x4463182108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step113389 : Forces 13 101 11 [1,8,5,0,6,0,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step60756 : Forces 13 101 10 [1,8,5,0,6,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113385⟩, True.intro⟩, step113386⟩, step113387⟩, True.intro⟩, step113388⟩, step113389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28345 : Forces 13 101 9 [1,8,5,0,6,0,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60756
  decide +kernel

theorem step28346 : Forces 13 101 9 [1,0,5,8,6,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step60757 : Forces 13 101 10 [1,0,5,0,6,8,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step60758 : Forces 13 101 10 [1,9,5,0,6,8,0,2,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step60759 : Forces 13 101 10 [1,0,5,9,6,8,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step60760 : Forces 13 101 10 [1,0,5,0,6,8,9,2,0,0,4,3] [] Required := by
  refine priced 3335 [(139,p 0x1964c4a0624e292612929320831a3082),(486,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step60761 : Forces 13 101 10 [1,0,5,0,6,8,0,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step113390 : Forces 13 101 11 [1,0,5,0,6,8,0,2,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113391 : Forces 13 101 11 [1,10,5,0,6,8,0,2,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step113392 : Forces 13 101 11 [1,0,5,10,6,8,0,2,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step113393 : Forces 13 101 11 [1,0,5,0,6,8,10,2,0,9,4,3] [] Required := by
  refine priced 10002 [(139,p 0x64c4a0624e2d2614929320831a3082),(139,p 0x64c4a0624e292612929120831a3082),(1805,p 0x13252812938b10830e1882)] ?_
  decide +kernel

theorem step113394 : Forces 13 101 11 [1,0,5,0,6,8,0,2,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step60762 : Forces 13 101 10 [1,0,5,0,6,8,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step113390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113391⟩, True.intro⟩, step113392⟩, True.intro⟩, True.intro⟩, step113393⟩, True.intro⟩, step113394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28347 : Forces 13 101 9 [1,0,5,0,6,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60758⟩, True.intro⟩, step60759⟩, True.intro⟩, True.intro⟩, step60760⟩, True.intro⟩, step60761⟩, step60762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60763 : Forces 13 101 10 [1,0,5,0,6,0,8,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step60764 : Forces 13 101 10 [1,9,5,0,6,0,8,2,0,0,4,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step60765 : Forces 13 101 10 [1,0,5,9,6,0,8,2,0,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(833,p 0x65525281293911cc5122082),(417,p 0x194c94a04a4e1cc60e1882)] ?_
  decide +kernel

theorem step60766 : Forces 13 101 10 [1,0,5,0,6,9,8,2,0,0,4,3] [] Required := by
  refine priced 3335 [(139,p 0x1964c4a0624e292612929320831a3082),(486,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step60767 : Forces 13 101 10 [1,0,5,0,6,0,8,2,9,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step181137 : Forces 13 101 12 [1,0,5,0,6,0,8,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step181138 : Forces 13 101 12 [1,11,5,0,6,0,8,2,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step181139 : Forces 13 101 12 [1,0,5,11,6,0,8,2,0,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step181140 : Forces 13 101 12 [1,0,5,0,6,11,8,2,0,9,4,3] [] Required := by
  refine priced 5000 [(96,p 0x64c4a0624e29261292912083162882),(481,p 0x15292812938b14830e1882),(577,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step181141 : Forces 13 101 12 [1,0,5,0,6,0,8,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113395 : Forces 13 101 11 [1,0,5,0,6,0,8,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step181137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step181138⟩, True.intro⟩, step181139⟩, True.intro⟩, step181140⟩, True.intro⟩, True.intro⟩, step181141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60768 : Forces 13 101 10 [1,0,5,0,6,0,8,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step113395
  decide +kernel

theorem step28348 : Forces 13 101 9 [1,0,5,0,6,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60764⟩, True.intro⟩, step60765⟩, True.intro⟩, step60766⟩, True.intro⟩, True.intro⟩, step60767⟩, step60768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28349 : Forces 13 101 9 [1,0,5,0,6,0,0,2,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step60769 : Forces 13 101 10 [1,0,5,0,6,0,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step60770 : Forces 13 101 10 [1,9,5,0,6,0,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step60771 : Forces 13 101 10 [1,0,5,9,6,0,0,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step60772 : Forces 13 101 10 [1,0,5,0,6,9,0,2,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step113396 : Forces 13 101 11 [1,0,5,0,6,0,9,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step113397 : Forces 13 101 11 [1,10,5,0,6,0,9,2,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step113398 : Forces 13 101 11 [1,0,5,10,6,0,9,2,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step113399 : Forces 13 101 11 [1,0,5,0,6,10,9,2,0,8,4,3] [] Required := by
  refine priced 10004 [(417,p 0x64c4a0624e2d261292912083162882),(416,p 0x992940b14830e1882),(1250,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step113400 : Forces 13 101 11 [1,0,5,0,6,0,9,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60773 : Forces 13 101 10 [1,0,5,0,6,0,9,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113397⟩, True.intro⟩, step113398⟩, True.intro⟩, step113399⟩, True.intro⟩, True.intro⟩, step113400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60774 : Forces 13 101 10 [1,0,5,0,6,0,0,2,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step28350 : Forces 13 101 9 [1,0,5,0,6,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60770⟩, True.intro⟩, step60771⟩, True.intro⟩, step60772⟩, step60773⟩, True.intro⟩, step60774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12995 : Forces 13 101 8 [1,0,5,0,6,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28345⟩, True.intro⟩, step28346⟩, True.intro⟩, step28347⟩, step28348⟩, True.intro⟩, step28349⟩, step28350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5979 : Forces 13 101 7 [1,0,5,0,6,0,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12995
  decide +kernel

theorem step28351 : Forces 13 101 9 [1,0,5,0,0,6,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step113401 : Forces 13 101 11 [1,8,5,0,0,6,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step113402 : Forces 13 101 11 [1,8,5,10,0,6,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a0992731118a40c51852882942),(834,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step181142 : Forces 13 101 12 [1,8,5,0,10,6,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step181143 : Forces 13 101 12 [1,8,5,11,10,6,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step181144 : Forces 13 101 12 [1,8,5,0,10,6,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step181145 : Forces 13 101 12 [1,8,5,0,10,6,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181146 : Forces 13 101 12 [1,8,5,0,10,6,0,2,0,11,4,3] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0990730839468c41852082902),(1333,p 0x99294111ce6122106),(667,p 0x992940839c2108)] ?_
  decide +kernel

theorem step113403 : Forces 13 101 11 [1,8,5,0,10,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181143⟩, True.intro⟩, True.intro⟩, step181144⟩, True.intro⟩, step181145⟩, step181146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113404 : Forces 13 101 11 [1,8,5,0,0,6,10,2,0,0,4,3] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271a58841842082102),(2,p 0x65325281a2908),(2,p 0x5532528162108)] ?_
  decide +kernel

theorem step113405 : Forces 13 101 11 [1,8,5,0,0,6,0,2,10,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a41324e62268c41852082902),(1,p 0x19314918a41324e62268c41842082102),(1,p 0x5a944483986922106)] ?_
  decide +kernel

theorem step113406 : Forces 13 101 11 [1,8,5,0,0,6,0,2,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step60775 : Forces 13 101 10 [1,8,5,0,0,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113402⟩, step113403⟩, True.intro⟩, step113404⟩, True.intro⟩, step113405⟩, step113406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28352 : Forces 13 101 9 [1,8,5,0,0,6,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60775
  decide +kernel

theorem step28353 : Forces 13 101 9 [1,0,5,8,0,6,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(345,p 0x32c98941324e622394818a3162882),(517,p 0x32c98941324e622314818a3122082),(690,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step60776 : Forces 13 101 10 [1,0,5,0,8,6,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step60777 : Forces 13 101 10 [1,9,5,0,8,6,0,2,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step60778 : Forces 13 101 10 [1,0,5,9,8,6,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step60779 : Forces 13 101 10 [1,0,5,0,8,6,9,2,0,0,4,3] [] Required := by
  refine priced 3335 [(139,p 0x1964c4a0624e292612929320831a3082),(486,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step60780 : Forces 13 101 10 [1,0,5,0,8,6,0,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60781 : Forces 13 101 10 [1,0,5,0,8,6,0,2,0,9,4,3] [] Required := by
  refine priced 10000 [(143,p 0xc98941320e610728d1883162882),(714,p 0xc98941320e610728d1883122082),(572,p 0x4c94a0890730b10830e1882),(571,p 0x4c94a088e730910830e1882)] ?_
  decide +kernel

theorem step28354 : Forces 13 101 9 [1,0,5,0,8,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60777⟩, True.intro⟩, step60778⟩, True.intro⟩, True.intro⟩, step60779⟩, True.intro⟩, step60780⟩, step60781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28355 : Forces 13 101 9 [1,0,5,0,0,6,8,2,0,0,4,3] [] Required := by
  refine priced 10002 [(404,p 0x32c98940c49c624c4d120831a3082),(278,p 0x194c94a04a4e34b1083122082),(154,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(97,p 0x32992940d14840e1882),(56,p 0x32992940d10840e1882),(376,p 0x32992940b10840e1882),(56,p 0x2a992940b10840e1882)] ?_
  decide +kernel

theorem step28356 : Forces 13 101 9 [1,0,5,0,0,6,0,2,8,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482649cc44d1883122082),(556,p 0x41ce2c910830e1882)] ?_
  decide +kernel

theorem step28357 : Forces 13 101 9 [1,0,5,0,0,6,0,2,0,8,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1931282641cc44d1883122082),(834,p 0x1325282241cc34b10830e1882),(416,p 0x4c94a041ce34910830e1882)] ?_
  decide +kernel

theorem step12996 : Forces 13 101 8 [1,0,5,0,0,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28352⟩, True.intro⟩, step28353⟩, step28354⟩, True.intro⟩, step28355⟩, True.intro⟩, step28356⟩, step28357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5980 : Forces 13 101 7 [1,0,5,0,0,6,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12996
  decide +kernel

theorem step60782 : Forces 13 101 10 [1,0,5,0,0,0,6,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step60783 : Forces 13 101 10 [1,9,5,0,0,0,6,2,0,0,4,3] [] Required := by
  refine priced 10002 [(345,p 0x32c98940c49c9a278c41852082902),(172,p 0x32a92940949c89a58a41842082102),(1380,p 0xca64a502527226962106),(344,p 0x65325281a5962106),(690,p 0x294a)] ?_
  decide +kernel

theorem step60784 : Forces 13 101 10 [1,0,5,9,0,0,6,2,0,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x32c98940c49c9a241481ca3162882),(833,p 0x32a92940949c89e294814a3122082),(417,p 0x653252812938f14a50e1882)] ?_
  decide +kernel

theorem step113407 : Forces 13 101 11 [1,0,5,0,9,0,6,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step269014 : Forces 13 101 13 [1,10,5,0,9,0,6,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step269015 : Forces 13 101 13 [1,10,5,12,9,0,6,2,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step269016 : Forces 13 101 13 [1,10,5,0,9,12,6,2,0,0,4,3] [] Required := by
  refine priced 10001 [(526,p 0x32a92940949c68a41842082102),(1579,p 0xcaa4a502527162106),(527,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step269017 : Forces 13 101 13 [1,10,5,0,9,0,6,2,12,0,4,3] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c931488c41852082902),(445,p 0xc98a48c5205a8e4c931488c41852082902),(222,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step269018 : Forces 13 101 13 [1,10,5,0,9,0,6,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step181147 : Forces 13 101 12 [1,10,5,0,9,0,6,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step269014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269015⟩, True.intro⟩, step269016⟩, True.intro⟩, True.intro⟩, step269017⟩, step269018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113408 : Forces 13 101 11 [1,10,5,0,9,0,6,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step181147
  decide +kernel

theorem step113409 : Forces 13 101 11 [1,0,5,10,9,0,6,2,0,0,4,3] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e4c831441881cc3162882),(714,p 0x655252812939118c5122082),(477,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step113410 : Forces 13 101 11 [1,0,5,0,9,10,6,2,0,0,4,3] [] Required := by
  refine priced 10002 [(139,p 0x1964c4a0624e2d2614929320831a3082),(139,p 0x1964c4a0624e292612929120831a3082),(1805,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step113411 : Forces 13 101 11 [1,0,5,0,9,0,6,2,10,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262911c83162882)] ?_
  decide +kernel

theorem step113412 : Forces 13 101 11 [1,0,5,0,9,0,6,2,0,10,4,3] [] Required := by
  refine priced 10003 [(667,p 0xc98940c49c99062911883162882),(666,p 0x4c94a088c628b10830e1882)] ?_
  decide +kernel

theorem step60785 : Forces 13 101 10 [1,0,5,0,9,0,6,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113408⟩, True.intro⟩, step113409⟩, True.intro⟩, step113410⟩, True.intro⟩, True.intro⟩, step113411⟩, step113412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60786 : Forces 13 101 10 [1,0,5,0,0,9,6,2,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c624c4d120831a3082),(652,p 0xca64a5034b10830e1882),(217,p 0xca64a502c910830e1882),(218,p 0xba64a502c910830e1882),(217,p 0x2e992940b10840e1882)] ?_
  decide +kernel

theorem step60787 : Forces 13 101 10 [1,0,5,0,0,0,6,2,9,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x326292314818a3934d11c83162882),(384,p 0x326292314818a39344f1883162882),(385,p 0x16a5112c910830e1882)] ?_
  decide +kernel

theorem step60788 : Forces 13 101 10 [1,0,5,0,0,0,6,2,0,9,4,3] [] Required := by
  refine priced 10004 [(167,p 0x1931281893954511c83162882),(500,p 0x19312818939344f1883162882),(500,p 0x1294912c910830e1882),(666,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step28358 : Forces 13 101 9 [1,0,5,0,0,0,6,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60783⟩, True.intro⟩, step60784⟩, step60785⟩, step60786⟩, True.intro⟩, True.intro⟩, step60787⟩, step60788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12997 : Forces 13 101 8 [1,0,5,0,0,0,6,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step28358
  decide +kernel

theorem step5981 : Forces 13 101 7 [1,0,5,0,0,0,6,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12997
  decide +kernel

theorem step5982 : Forces 13 101 7 [1,0,5,0,0,0,0,2,6,0,4,3] [] Required := by
  refine priced 9999 [(648,p 0x64c52462904d34cd1883162882),(185,p 0x64c52462904d344d1483122082),(278,p 0x64c52462904d334b1483122082),(46,p 0x44d2c910830e1882),(417,p 0x1134b10840e1882),(46,p 0x22318c10840e1882)] ?_
  decide +kernel

theorem step5983 : Forces 13 101 7 [1,0,5,0,0,0,0,2,0,6,4,3] [] Required := by
  refine priced 10005 [(313,p 0x32625055144d1883162882),(312,p 0x3262504d144d1883122082),(313,p 0x3262504d144d1483122082),(625,p 0x264a5045134b10830e1882),(312,p 0x1134b10840e1882)] ?_
  decide +kernel

theorem step2284 : Forces 13 101 6 [1,0,5,0,0,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step5976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5977⟩, True.intro⟩, step5978⟩, step5979⟩, step5980⟩, step5981⟩, True.intro⟩, step5982⟩, step5983⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
