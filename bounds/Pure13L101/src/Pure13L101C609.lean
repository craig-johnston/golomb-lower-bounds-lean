import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13811 : Forces 13 101 8 [1,0,5,0,0,0,3,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step13812 : Forces 13 101 8 [1,7,5,0,0,0,3,0,0,0,2,4] [] Required := by
  refine priced 10002 [(1429,p 0x6574c941c89e58a41842082102),(1428,p 0x5d344841c7962108),(1429,p 0x94a4294a)] ?_
  decide +kernel

theorem step13813 : Forces 13 101 8 [1,0,5,7,0,0,3,0,0,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0x65964b41c9a241481ca3162882),(263,p 0x6594c941c89e314814a3122082),(790,p 0x6574c941c89e294814a3122082),(263,p 0x32ba64a0e44f14a4122082)] ?_
  decide +kernel

theorem step30003 : Forces 13 101 9 [1,0,5,0,7,0,3,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117648 : Forces 13 101 11 [1,8,5,0,7,0,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117649 : Forces 13 101 11 [1,8,5,10,7,0,3,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117650 : Forces 13 101 11 [1,8,5,0,7,10,3,0,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step117651 : Forces 13 101 11 [1,8,5,0,7,0,3,10,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step187612 : Forces 13 101 12 [1,8,5,0,7,0,3,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187613 : Forces 13 101 12 [1,8,5,11,7,0,3,0,10,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step187614 : Forces 13 101 12 [1,8,5,0,7,11,3,0,10,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187615 : Forces 13 101 12 [1,8,5,0,7,0,3,11,10,0,2,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step187616 : Forces 13 101 12 [1,8,5,0,7,0,3,0,10,11,2,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117652 : Forces 13 101 11 [1,8,5,0,7,0,3,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step187612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187613⟩, True.intro⟩, step187614⟩, True.intro⟩, step187615⟩, True.intro⟩, step187616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117653 : Forces 13 101 11 [1,8,5,0,7,0,3,0,0,10,2,4] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step63734 : Forces 13 101 10 [1,8,5,0,7,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117649⟩, True.intro⟩, step117650⟩, True.intro⟩, step117651⟩, step117652⟩, step117653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30004 : Forces 13 101 9 [1,8,5,0,7,0,3,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63734
  decide +kernel

theorem step30005 : Forces 13 101 9 [1,0,5,8,7,0,3,0,0,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x19653250722398a18c4122082)] ?_
  decide +kernel

theorem step30006 : Forces 13 101 9 [1,0,5,0,7,8,3,0,0,0,2,4] [] Required := by
  refine priced 10003 [(707,p 0x32ca64a0e250610828f1883122082),(217,p 0x19653250710830b14830e1882),(598,p 0x195d3250710830b10830e1882),(489,p 0xca6890838910830e1882),(272,p 0x25290a1082)] ?_
  decide +kernel

theorem step63735 : Forces 13 101 10 [1,0,5,0,7,0,3,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step275633 : Forces 13 101 13 [1,9,5,0,7,0,3,8,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step275634 : Forces 13 101 13 [1,9,5,12,7,0,3,8,0,0,2,4] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step275635 : Forces 13 101 13 [1,9,5,0,7,12,3,8,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step361303 : Forces 13 101 14 [1,9,5,0,7,0,3,8,12,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step361304 : Forces 13 101 14 [1,9,5,13,7,0,3,8,12,0,2,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step361305 : Forces 13 101 14 [1,9,5,0,7,13,3,8,12,0,2,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step361306 : Forces 13 101 14 [1,9,5,0,7,0,3,8,12,13,2,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step275636 : Forces 13 101 13 [1,9,5,0,7,0,3,8,12,0,2,4] [] Required := by
  refine splitGap ?_ step361303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361304⟩, True.intro⟩, step361305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275637 : Forces 13 101 13 [1,9,5,0,7,0,3,8,0,12,2,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step187617 : Forces 13 101 12 [1,9,5,0,7,0,3,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step275633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275634⟩, True.intro⟩, step275635⟩, True.intro⟩, True.intro⟩, step275636⟩, step275637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117654 : Forces 13 101 11 [1,9,5,0,7,0,3,8,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step187617
  decide +kernel

theorem step63736 : Forces 13 101 10 [1,9,5,0,7,0,3,8,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117654
  decide +kernel

theorem step63737 : Forces 13 101 10 [1,0,5,9,7,0,3,8,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63738 : Forces 13 101 10 [1,0,5,0,7,9,3,8,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63739 : Forces 13 101 10 [1,0,5,0,7,0,3,8,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63740 : Forces 13 101 10 [1,0,5,0,7,0,3,8,0,9,2,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step30007 : Forces 13 101 9 [1,0,5,0,7,0,3,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63736⟩, True.intro⟩, step63737⟩, True.intro⟩, step63738⟩, True.intro⟩, True.intro⟩, step63739⟩, step63740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63741 : Forces 13 101 10 [1,0,5,0,7,0,3,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187618 : Forces 13 101 12 [1,9,5,0,7,0,3,0,8,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187619 : Forces 13 101 12 [1,9,5,11,7,0,3,0,8,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step187620 : Forces 13 101 12 [1,9,5,0,7,11,3,0,8,0,2,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187621 : Forces 13 101 12 [1,9,5,0,7,0,3,11,8,0,2,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step187622 : Forces 13 101 12 [1,9,5,0,7,0,3,0,8,11,2,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step117655 : Forces 13 101 11 [1,9,5,0,7,0,3,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step187618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187619⟩, True.intro⟩, step187620⟩, True.intro⟩, step187621⟩, True.intro⟩, step187622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63742 : Forces 13 101 10 [1,9,5,0,7,0,3,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117655
  decide +kernel

theorem step63743 : Forces 13 101 10 [1,0,5,9,7,0,3,0,8,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step117656 : Forces 13 101 11 [1,0,5,0,7,9,3,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step117657 : Forces 13 101 11 [1,10,5,0,7,9,3,0,8,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step117658 : Forces 13 101 11 [1,0,5,10,7,9,3,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step117659 : Forces 13 101 11 [1,0,5,0,7,9,3,10,8,0,2,4] [] Required := by
  refine priced 9999 [(291,p 0xc98a48c520628e314616a29320831e3882),(132,p 0x326292314814a3911c831a3082),(1244,p 0x629414840e1882),(105,p 0xa1082)] ?_
  decide +kernel

theorem step117660 : Forces 13 101 11 [1,0,5,0,7,9,3,0,8,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step63744 : Forces 13 101 10 [1,0,5,0,7,9,3,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step117656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117657⟩, True.intro⟩, step117658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117659⟩, True.intro⟩, step117660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63745 : Forces 13 101 10 [1,0,5,0,7,0,3,9,8,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63746 : Forces 13 101 10 [1,0,5,0,7,0,3,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30008 : Forces 13 101 9 [1,0,5,0,7,0,3,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63742⟩, True.intro⟩, step63743⟩, True.intro⟩, step63744⟩, True.intro⟩, step63745⟩, True.intro⟩, step63746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30009 : Forces 13 101 9 [1,0,5,0,7,0,3,0,0,8,2,4] [] Required := by
  refine priced 10002 [(417,p 0x1964c41c990628f1c83162882),(416,p 0x194c941c88e628b14830e1882),(834,p 0x1544841c78c628b10830e1882),(208,p 0x4d121070e630b10830e1882),(208,p 0x1344841c398c10840e1882)] ?_
  decide +kernel

theorem step13814 : Forces 13 101 8 [1,0,5,0,7,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step30003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30004⟩, True.intro⟩, step30005⟩, True.intro⟩, step30006⟩, True.intro⟩, step30007⟩, step30008⟩, step30009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30010 : Forces 13 101 9 [1,0,5,0,0,7,3,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step30011 : Forces 13 101 9 [1,8,5,0,0,7,3,0,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x5d344841c6922106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step30012 : Forces 13 101 9 [1,0,5,8,0,7,3,0,0,0,2,4] [] Required := by
  refine priced 10001 [(357,p 0x32cb25a0e25062239481ca3162882),(179,p 0x32ca64a0e21061e314814a3122082),(893,p 0x32ba64a0e21061e294814a3122082),(178,p 0x329a2420e14a50e1882)] ?_
  decide +kernel

theorem step30013 : Forces 13 101 9 [1,0,5,0,8,7,3,0,0,0,2,4] [] Required := by
  refine priced 10003 [(707,p 0x32ca64a0e250610828f1883122082),(217,p 0x19653250710830b14830e1882),(598,p 0x195d3250710830b10830e1882),(489,p 0xca6890838910830e1882),(272,p 0x25290a1082)] ?_
  decide +kernel

theorem step30014 : Forces 13 101 9 [1,0,5,0,0,7,3,8,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step30015 : Forces 13 101 9 [1,0,5,0,0,7,3,0,8,0,2,4] [] Required := by
  refine priced 10001 [(111,p 0x3262924c941c4a0c44f1883122082),(889,p 0x3262924c941c4a0c3cd1483122082),(111,p 0x3262924c941c420c3cd1483122082),(667,p 0x325a924c941c420c3cb10830e1882),(333,p 0x14a50a1082)] ?_
  decide +kernel

theorem step30016 : Forces 13 101 9 [1,0,5,0,0,7,3,0,0,8,2,4] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step13815 : Forces 13 101 8 [1,0,5,0,0,7,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step30010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30011⟩, True.intro⟩, step30012⟩, step30013⟩, True.intro⟩, True.intro⟩, step30014⟩, step30015⟩, step30016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30017 : Forces 13 101 9 [1,0,5,0,0,0,3,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step30018 : Forces 13 101 9 [1,8,5,0,0,0,3,7,0,0,2,4] [] Required := by
  refine priced 10000 [(909,p 0x32b92940949c89e58a41842082102),(1818,p 0x65325281e5922106),(909,p 0x94a47962108),(2728,p 0x294a)] ?_
  decide +kernel

theorem step30019 : Forces 13 101 9 [1,0,5,8,0,0,3,7,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x32c98940c49c9a241481ca3162882),(666,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step63747 : Forces 13 101 10 [1,0,5,0,8,0,3,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63748 : Forces 13 101 10 [1,9,5,0,8,0,3,7,0,0,2,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step63749 : Forces 13 101 10 [1,0,5,9,8,0,3,7,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63750 : Forces 13 101 10 [1,0,5,0,8,9,3,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63751 : Forces 13 101 10 [1,0,5,0,8,0,3,7,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63752 : Forces 13 101 10 [1,0,5,0,8,0,3,7,0,9,2,4] [] Required := by
  refine priced 10002 [(682,p 0xc98940c49c990628f1883162882),(113,p 0x94a488e628b14830e1882),(1023,p 0x25290e630910830e1882)] ?_
  decide +kernel

theorem step30020 : Forces 13 101 9 [1,0,5,0,8,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63748⟩, True.intro⟩, step63749⟩, True.intro⟩, step63750⟩, True.intro⟩, True.intro⟩, step63751⟩, step63752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30021 : Forces 13 101 9 [1,0,5,0,0,8,3,7,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step30022 : Forces 13 101 9 [1,0,5,0,0,0,3,7,8,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step30023 : Forces 13 101 9 [1,0,5,0,0,0,3,7,0,8,2,4] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step13816 : Forces 13 101 8 [1,0,5,0,0,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step30017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30018⟩, True.intro⟩, step30019⟩, step30020⟩, step30021⟩, True.intro⟩, True.intro⟩, step30022⟩, step30023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30024 : Forces 13 101 9 [1,0,5,0,0,0,3,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step117661 : Forces 13 101 11 [1,8,5,0,0,0,3,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step117662 : Forces 13 101 11 [1,8,5,10,0,0,3,0,7,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x64b52499283913c62902946),(1,p 0x325a924c941c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step187623 : Forces 13 101 12 [1,8,5,0,10,0,3,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187624 : Forces 13 101 12 [1,8,5,11,10,0,3,0,7,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step187625 : Forces 13 101 12 [1,8,5,0,10,11,3,0,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187626 : Forces 13 101 12 [1,8,5,0,10,0,3,11,7,0,2,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step187627 : Forces 13 101 12 [1,8,5,0,10,0,3,0,7,11,2,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117663 : Forces 13 101 11 [1,8,5,0,10,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step187623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187624⟩, True.intro⟩, step187625⟩, True.intro⟩, step187626⟩, True.intro⟩, step187627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117664 : Forces 13 101 11 [1,8,5,0,0,10,3,0,7,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step117665 : Forces 13 101 11 [1,8,5,0,0,0,3,10,7,0,2,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step117666 : Forces 13 101 11 [1,8,5,0,0,0,3,0,7,10,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e58a41842082102),(1,p 0x132507227962906)] ?_
  decide +kernel

theorem step63753 : Forces 13 101 10 [1,8,5,0,0,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117662⟩, step117663⟩, step117664⟩, True.intro⟩, step117665⟩, True.intro⟩, step117666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30025 : Forces 13 101 9 [1,8,5,0,0,0,3,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63753
  decide +kernel

theorem step30026 : Forces 13 101 9 [1,0,5,8,0,0,3,0,7,0,2,4] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step63754 : Forces 13 101 10 [1,0,5,0,8,0,3,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187628 : Forces 13 101 12 [1,9,5,0,8,0,3,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187629 : Forces 13 101 12 [1,9,5,11,8,0,3,0,7,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step187630 : Forces 13 101 12 [1,9,5,0,8,11,3,0,7,0,2,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187631 : Forces 13 101 12 [1,9,5,0,8,0,3,11,7,0,2,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step187632 : Forces 13 101 12 [1,9,5,0,8,0,3,0,7,11,2,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step117667 : Forces 13 101 11 [1,9,5,0,8,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step187628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187629⟩, True.intro⟩, step187630⟩, True.intro⟩, step187631⟩, True.intro⟩, step187632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63755 : Forces 13 101 10 [1,9,5,0,8,0,3,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117667
  decide +kernel

theorem step63756 : Forces 13 101 10 [1,0,5,9,8,0,3,0,7,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step117668 : Forces 13 101 11 [1,0,5,0,8,9,3,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step361307 : Forces 13 101 14 [1,10,5,0,8,9,3,0,7,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step361308 : Forces 13 101 14 [1,10,5,13,8,9,3,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step361309 : Forces 13 101 14 [1,10,5,0,8,9,3,13,7,0,2,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step361310 : Forces 13 101 14 [1,10,5,0,8,9,3,0,7,13,2,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step275638 : Forces 13 101 13 [1,10,5,0,8,9,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step361307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361309⟩, True.intro⟩, step361310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187633 : Forces 13 101 12 [1,10,5,0,8,9,3,0,7,0,2,4] [] Required := by
  refine advance 5 7 ?_ step275638
  decide +kernel

theorem step117669 : Forces 13 101 11 [1,10,5,0,8,9,3,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step187633
  decide +kernel

theorem step117670 : Forces 13 101 11 [1,0,5,10,8,9,3,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step117671 : Forces 13 101 11 [1,0,5,0,8,9,3,10,7,0,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step117672 : Forces 13 101 11 [1,0,5,0,8,9,3,0,7,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63757 : Forces 13 101 10 [1,0,5,0,8,9,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117669⟩, True.intro⟩, step117670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117671⟩, True.intro⟩, step117672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63758 : Forces 13 101 10 [1,0,5,0,8,0,3,9,7,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63759 : Forces 13 101 10 [1,0,5,0,8,0,3,0,7,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30027 : Forces 13 101 9 [1,0,5,0,8,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63755⟩, True.intro⟩, step63756⟩, True.intro⟩, step63757⟩, True.intro⟩, step63758⟩, True.intro⟩, step63759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30028 : Forces 13 101 9 [1,0,5,0,0,8,3,0,7,0,2,4] [] Required := by
  refine priced 10001 [(111,p 0x3262924c941c4a0c44f1883122082),(889,p 0x3262924c941c4a0c3cd1483122082),(111,p 0x3262924c941c420c3cd1483122082),(667,p 0x325a924c941c420c3cb10830e1882),(333,p 0x14a50a1082)] ?_
  decide +kernel

theorem step30029 : Forces 13 101 9 [1,0,5,0,0,0,3,8,7,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step30030 : Forces 13 101 9 [1,0,5,0,0,0,3,0,7,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13817 : Forces 13 101 8 [1,0,5,0,0,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step30024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30025⟩, True.intro⟩, step30026⟩, step30027⟩, step30028⟩, True.intro⟩, step30029⟩, True.intro⟩, step30030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13818 : Forces 13 101 8 [1,0,5,0,0,0,3,0,0,7,2,4] [] Required := by
  refine priced 10005 [(541,p 0x32c98839344f1c83162882),(135,p 0x3299083913cb1483122082),(135,p 0x2a890838f34b14830e1882),(946,p 0x2a890838f34910830e1882),(135,p 0x26890838d2c910830e1882)] ?_
  decide +kernel

theorem step6617 : Forces 13 101 7 [1,0,5,0,0,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13812⟩, True.intro⟩, step13813⟩, step13814⟩, step13815⟩, True.intro⟩, step13816⟩, step13817⟩, step13818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2690 : Forces 13 101 6 [1,0,5,0,0,0,3,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6617
  decide +kernel

theorem step13819 : Forces 13 101 8 [1,0,0,5,0,0,3,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

end Pure13L101
