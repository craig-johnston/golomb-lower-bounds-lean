import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30054 : Forces 13 101 9 [1,0,7,0,5,0,3,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117746 : Forces 13 101 11 [1,8,7,0,5,0,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117747 : Forces 13 101 11 [1,8,7,10,5,0,3,0,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step117748 : Forces 13 101 11 [1,8,7,0,5,10,3,0,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step187748 : Forces 13 101 12 [1,8,7,0,5,0,3,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187749 : Forces 13 101 12 [1,8,7,11,5,0,3,10,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step187750 : Forces 13 101 12 [1,8,7,0,5,11,3,10,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step275721 : Forces 13 101 13 [1,8,7,0,5,0,3,10,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275722 : Forces 13 101 13 [1,8,7,12,5,0,3,10,11,0,2,4] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step275723 : Forces 13 101 13 [1,8,7,0,5,12,3,10,11,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step275724 : Forces 13 101 13 [1,8,7,0,5,0,3,10,11,12,2,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step187751 : Forces 13 101 12 [1,8,7,0,5,0,3,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step275721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275722⟩, True.intro⟩, step275723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187752 : Forces 13 101 12 [1,8,7,0,5,0,3,10,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117749 : Forces 13 101 11 [1,8,7,0,5,0,3,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step187748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187749⟩, True.intro⟩, step187750⟩, True.intro⟩, True.intro⟩, step187751⟩, step187752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187753 : Forces 13 101 12 [1,8,7,0,5,0,3,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187754 : Forces 13 101 12 [1,8,7,11,5,0,3,0,10,0,2,4] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step187755 : Forces 13 101 12 [1,8,7,0,5,11,3,0,10,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step275725 : Forces 13 101 13 [1,8,7,0,5,0,3,11,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275726 : Forces 13 101 13 [1,8,7,12,5,0,3,11,10,0,2,4] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step275727 : Forces 13 101 13 [1,8,7,0,5,12,3,11,10,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step275728 : Forces 13 101 13 [1,8,7,0,5,0,3,11,10,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step187756 : Forces 13 101 12 [1,8,7,0,5,0,3,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step275725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275726⟩, True.intro⟩, step275727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187757 : Forces 13 101 12 [1,8,7,0,5,0,3,0,10,11,2,4] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step117750 : Forces 13 101 11 [1,8,7,0,5,0,3,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step187753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187754⟩, True.intro⟩, step187755⟩, True.intro⟩, step187756⟩, True.intro⟩, step187757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117751 : Forces 13 101 11 [1,8,7,0,5,0,3,0,0,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63776 : Forces 13 101 10 [1,8,7,0,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117747⟩, True.intro⟩, step117748⟩, True.intro⟩, step117749⟩, step117750⟩, step117751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30055 : Forces 13 101 9 [1,8,7,0,5,0,3,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63776
  decide +kernel

theorem step30056 : Forces 13 101 9 [1,0,7,8,5,0,3,0,0,0,2,4] [] Required := by
  refine priced 10004 [(462,p 0x32cb2620e44831441881cc3162882),(153,p 0x19653250722418a1cc4162882),(462,p 0x19653250722398a18c4122082),(154,p 0x195d3250722398a18c4122082)] ?_
  decide +kernel

theorem step30057 : Forces 13 101 9 [1,0,7,0,5,8,3,0,0,0,2,4] [] Required := by
  refine priced 10003 [(707,p 0x32ca64a0e250610828f1883122082),(217,p 0x19653250710830b14830e1882),(598,p 0x195d3250710830b10830e1882),(489,p 0xca6890838910830e1882),(272,p 0x25290a1082)] ?_
  decide +kernel

theorem step63777 : Forces 13 101 10 [1,0,7,0,5,0,3,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step275729 : Forces 13 101 13 [1,9,7,0,5,0,3,8,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step275730 : Forces 13 101 13 [1,9,7,12,5,0,3,8,0,0,2,4] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step275731 : Forces 13 101 13 [1,9,7,0,5,12,3,8,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step275732 : Forces 13 101 13 [1,9,7,0,5,0,3,8,12,0,2,4] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931488e41852082902),(416,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step361343 : Forces 13 101 14 [1,9,7,0,5,0,3,8,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step361344 : Forces 13 101 14 [1,9,7,13,5,0,3,8,0,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361345 : Forces 13 101 14 [1,9,7,0,5,13,3,8,0,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step361346 : Forces 13 101 14 [1,9,7,0,5,0,3,8,13,12,2,4] [] Required := by
  refine priced 20 [(2,p 0x4c831478a41852082902),(1,p 0x398c)] ?_
  decide +kernel

theorem step275733 : Forces 13 101 13 [1,9,7,0,5,0,3,8,0,12,2,4] [] Required := by
  refine splitGap ?_ step361343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361344⟩, True.intro⟩, step361345⟩, True.intro⟩, True.intro⟩, step361346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187758 : Forces 13 101 12 [1,9,7,0,5,0,3,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step275729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275730⟩, True.intro⟩, step275731⟩, True.intro⟩, True.intro⟩, step275732⟩, step275733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117752 : Forces 13 101 11 [1,9,7,0,5,0,3,8,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step187758
  decide +kernel

theorem step63778 : Forces 13 101 10 [1,9,7,0,5,0,3,8,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117752
  decide +kernel

theorem step63779 : Forces 13 101 10 [1,0,7,9,5,0,3,8,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63780 : Forces 13 101 10 [1,0,7,0,5,9,3,8,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63781 : Forces 13 101 10 [1,0,7,0,5,0,3,8,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63782 : Forces 13 101 10 [1,0,7,0,5,0,3,8,0,9,2,4] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step30058 : Forces 13 101 9 [1,0,7,0,5,0,3,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63778⟩, True.intro⟩, step63779⟩, True.intro⟩, step63780⟩, True.intro⟩, True.intro⟩, step63781⟩, step63782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63783 : Forces 13 101 10 [1,0,7,0,5,0,3,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187759 : Forces 13 101 12 [1,9,7,0,5,0,3,0,8,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187760 : Forces 13 101 12 [1,9,7,11,5,0,3,0,8,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step187761 : Forces 13 101 12 [1,9,7,0,5,11,3,0,8,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step187762 : Forces 13 101 12 [1,9,7,0,5,0,3,11,8,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step187763 : Forces 13 101 12 [1,9,7,0,5,0,3,0,8,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117753 : Forces 13 101 11 [1,9,7,0,5,0,3,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step187759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187760⟩, True.intro⟩, step187761⟩, True.intro⟩, step187762⟩, True.intro⟩, step187763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63784 : Forces 13 101 10 [1,9,7,0,5,0,3,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117753
  decide +kernel

theorem step63785 : Forces 13 101 10 [1,0,7,9,5,0,3,0,8,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63786 : Forces 13 101 10 [1,0,7,0,5,9,3,0,8,0,2,4] [] Required := by
  refine priced 10004 [(286,p 0x193149325a0e250612828f1c83162882),(285,p 0x193149264a0e250610828f1483122082),(858,p 0xc98a493250710830d14830e1882)] ?_
  decide +kernel

theorem step63787 : Forces 13 101 10 [1,0,7,0,5,0,3,9,8,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63788 : Forces 13 101 10 [1,0,7,0,5,0,3,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30059 : Forces 13 101 9 [1,0,7,0,5,0,3,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63784⟩, True.intro⟩, step63785⟩, True.intro⟩, step63786⟩, True.intro⟩, step63787⟩, True.intro⟩, step63788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63789 : Forces 13 101 10 [1,0,7,0,5,0,3,0,0,8,2,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step63790 : Forces 13 101 10 [1,9,7,0,5,0,3,0,0,8,2,4] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step63791 : Forces 13 101 10 [1,0,7,9,5,0,3,0,0,8,2,4] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step63792 : Forces 13 101 10 [1,0,7,0,5,9,3,0,0,8,2,4] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step63793 : Forces 13 101 10 [1,0,7,0,5,0,3,9,0,8,2,4] [] Required := by
  refine priced 10003 [(513,p 0xc98940c49c990628f1883162882),(513,p 0xb92940949c88e628b14830e1882),(769,p 0x94a478c628b10830e1882),(384,p 0xa1082)] ?_
  decide +kernel

theorem step63794 : Forces 13 101 10 [1,0,7,0,5,0,3,0,9,8,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30060 : Forces 13 101 9 [1,0,7,0,5,0,3,0,0,8,2,4] [] Required := by
  refine splitGap ?_ step63789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63790⟩, True.intro⟩, step63791⟩, True.intro⟩, step63792⟩, True.intro⟩, step63793⟩, step63794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13829 : Forces 13 101 8 [1,0,7,0,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step30054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30055⟩, True.intro⟩, step30056⟩, True.intro⟩, step30057⟩, True.intro⟩, step30058⟩, step30059⟩, step30060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30061 : Forces 13 101 9 [1,0,0,7,5,0,3,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step117754 : Forces 13 101 11 [1,8,0,7,5,0,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117755 : Forces 13 101 11 [1,8,10,7,5,0,3,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117756 : Forces 13 101 11 [1,8,0,7,5,10,3,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step117757 : Forces 13 101 11 [1,8,0,7,5,0,3,10,0,0,2,4] [] Required := by
  refine priced 10001 [(556,p 0x1964b4a05a4e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step117758 : Forces 13 101 11 [1,8,0,7,5,0,3,0,10,0,2,4] [] Required := by
  refine priced 50 [(2,p 0x19314932620e4c8314418834518828c2),(1,p 0x1931492e4a0e44731439882c518828c2),(3,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step117759 : Forces 13 101 11 [1,8,0,7,5,0,3,0,0,10,2,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step63795 : Forces 13 101 10 [1,8,0,7,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117755⟩, True.intro⟩, True.intro⟩, step117756⟩, True.intro⟩, step117757⟩, step117758⟩, step117759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30062 : Forces 13 101 9 [1,8,0,7,5,0,3,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63795
  decide +kernel

theorem step30063 : Forces 13 101 9 [1,0,8,7,5,0,3,0,0,0,2,4] [] Required := by
  refine priced 10004 [(462,p 0x32cb2620e44831441881cc3162882),(153,p 0x19653250722418a1cc4162882),(462,p 0x19653250722398a18c4122082),(154,p 0x195d3250722398a18c4122082)] ?_
  decide +kernel

theorem step30064 : Forces 13 101 9 [1,0,0,7,5,8,3,0,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step30065 : Forces 13 101 9 [1,0,0,7,5,0,3,8,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step30066 : Forces 13 101 9 [1,0,0,7,5,0,3,0,8,0,2,4] [] Required := by
  refine priced 10000 [(179,p 0x32629264b41c99062873105962882),(446,p 0x32629264941c99062873105962882),(89,p 0x32629264941c88e62873105922082),(536,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step30067 : Forces 13 101 9 [1,0,0,7,5,0,3,0,0,8,2,4] [] Required := by
  refine priced 10003 [(556,p 0x1964c41c89062883107962882),(555,p 0x194c941c88e62873105922082)] ?_
  decide +kernel

theorem step13830 : Forces 13 101 8 [1,0,0,7,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step30061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30062⟩, step30063⟩, True.intro⟩, True.intro⟩, step30064⟩, True.intro⟩, step30065⟩, step30066⟩, step30067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13831 : Forces 13 101 8 [1,0,0,0,5,7,3,0,0,0,2,4] [] Required := by
  refine priced 9999 [(222,p 0x6594c941c420c21051e6922082),(1111,p 0x6594c941c420c21051e58e1882),(667,p 0x194d321071638e1882),(667,p 0x94a438a1082)] ?_
  decide +kernel

theorem step30068 : Forces 13 101 9 [1,0,0,0,5,0,3,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step187764 : Forces 13 101 12 [1,8,0,0,5,0,3,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step275734 : Forces 13 101 13 [1,8,11,0,5,0,3,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361347 : Forces 13 101 14 [1,8,11,12,5,0,3,7,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361348 : Forces 13 101 14 [1,8,11,12,5,13,3,7,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step361349 : Forces 13 101 14 [1,8,11,12,5,0,3,7,13,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step361350 : Forces 13 101 14 [1,8,11,12,5,0,3,7,0,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275735 : Forces 13 101 13 [1,8,11,12,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step361347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361348⟩, True.intro⟩, True.intro⟩, step361349⟩, step361350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275736 : Forces 13 101 13 [1,8,11,0,5,12,3,7,0,0,2,4] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step275737 : Forces 13 101 13 [1,8,11,0,5,0,3,7,12,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361351 : Forces 13 101 14 [1,8,11,0,5,0,3,7,0,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step361352 : Forces 13 101 14 [1,8,11,13,5,0,3,7,0,12,2,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step361353 : Forces 13 101 14 [1,8,11,0,5,13,3,7,0,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step361354 : Forces 13 101 14 [1,8,11,0,5,0,3,7,13,12,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275738 : Forces 13 101 13 [1,8,11,0,5,0,3,7,0,12,2,4] [] Required := by
  refine splitGap ?_ step361351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361352⟩, True.intro⟩, step361353⟩, True.intro⟩, True.intro⟩, step361354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187765 : Forces 13 101 12 [1,8,11,0,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275735⟩, True.intro⟩, step275736⟩, True.intro⟩, True.intro⟩, step275737⟩, step275738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275739 : Forces 13 101 13 [1,8,0,11,5,0,3,7,0,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361355 : Forces 13 101 14 [1,8,12,11,5,0,3,7,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361356 : Forces 13 101 14 [1,8,12,11,5,13,3,7,0,0,2,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step361357 : Forces 13 101 14 [1,8,12,11,5,0,3,7,13,0,2,4] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step410114 : Forces 13 101 15 [1,8,12,11,5,0,3,7,0,13,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step410115 : Forces 13 101 15 [1,8,12,11,5,14,3,7,0,13,2,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step410116 : Forces 13 101 15 [1,8,12,11,5,0,3,7,14,13,2,4] [] Required := by
  refine collision 1 5 7 11 36 ?_
  decide +kernel

theorem step361358 : Forces 13 101 14 [1,8,12,11,5,0,3,7,0,13,2,4] [] Required := by
  refine splitGap ?_ step410114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410115⟩, True.intro⟩, True.intro⟩, step410116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275740 : Forces 13 101 13 [1,8,12,11,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step361355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361356⟩, True.intro⟩, True.intro⟩, step361357⟩, step361358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275741 : Forces 13 101 13 [1,8,0,11,5,12,3,7,0,0,2,4] [] Required := by
  refine priced 9998 [(789,p 0x32c98940b49c4a4c3c518828c2),(132,p 0x195494a04a4e2c418820c2),(395,p 0xb52818c6)] ?_
  decide +kernel

theorem step275742 : Forces 13 101 13 [1,8,0,11,5,0,3,7,12,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step275743 : Forces 13 101 13 [1,8,0,11,5,0,3,7,0,12,2,4] [] Required := by
  refine priced 10003 [(702,p 0x64c4a0624e4c931441883c518828c2),(175,p 0x252922398a24318818c2)] ?_
  decide +kernel

theorem step187766 : Forces 13 101 12 [1,8,0,11,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step275739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275740⟩, True.intro⟩, True.intro⟩, step275741⟩, True.intro⟩, True.intro⟩, step275742⟩, step275743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187767 : Forces 13 101 12 [1,8,0,0,5,11,3,7,0,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187768 : Forces 13 101 12 [1,8,0,0,5,0,3,7,11,0,2,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step275744 : Forces 13 101 13 [1,8,0,0,5,0,3,7,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step410117 : Forces 13 101 15 [1,8,12,0,5,0,3,7,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step434831 : Forces 13 101 16 [1,8,12,14,5,0,3,7,0,11,2,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step434832 : Forces 13 101 16 [1,8,12,14,5,15,3,7,0,11,2,4] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step434833 : Forces 13 101 16 [1,8,12,14,5,0,3,7,15,11,2,4] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step410118 : Forces 13 101 15 [1,8,12,14,5,0,3,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step434831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434832⟩, True.intro⟩, True.intro⟩, step434833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410119 : Forces 13 101 15 [1,8,12,0,5,14,3,7,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410120 : Forces 13 101 15 [1,8,12,0,5,0,3,7,14,11,2,4] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step361359 : Forces 13 101 14 [1,8,12,0,5,0,3,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step410117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410118⟩, True.intro⟩, step410119⟩, True.intro⟩, True.intro⟩, step410120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275745 : Forces 13 101 13 [1,8,12,0,5,0,3,7,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361359
  decide +kernel

theorem step275746 : Forces 13 101 13 [1,8,0,12,5,0,3,7,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step275747 : Forces 13 101 13 [1,8,0,0,5,12,3,7,0,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step275748 : Forces 13 101 13 [1,8,0,0,5,0,3,7,12,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step187769 : Forces 13 101 12 [1,8,0,0,5,0,3,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step275744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275745⟩, step275746⟩, True.intro⟩, step275747⟩, True.intro⟩, True.intro⟩, step275748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117760 : Forces 13 101 11 [1,8,0,0,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step187764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187765⟩, step187766⟩, True.intro⟩, step187767⟩, True.intro⟩, True.intro⟩, step187768⟩, step187769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63796 : Forces 13 101 10 [1,8,0,0,5,0,3,7,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step117760
  decide +kernel

theorem step30069 : Forces 13 101 9 [1,8,0,0,5,0,3,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63796
  decide +kernel

theorem step63797 : Forces 13 101 10 [1,0,8,0,5,0,3,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63798 : Forces 13 101 10 [1,9,8,0,5,0,3,7,0,0,2,4] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step63799 : Forces 13 101 10 [1,0,8,9,5,0,3,7,0,0,2,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0624e4c831441881cc3162882),(666,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63800 : Forces 13 101 10 [1,0,8,0,5,9,3,7,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63801 : Forces 13 101 10 [1,0,8,0,5,0,3,7,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63802 : Forces 13 101 10 [1,0,8,0,5,0,3,7,0,9,2,4] [] Required := by
  refine priced 10003 [(513,p 0xc98940c49c990628f1883162882),(513,p 0xb92940949c88e628b14830e1882),(769,p 0x94a478c628b10830e1882),(384,p 0xa1082)] ?_
  decide +kernel

theorem step30070 : Forces 13 101 9 [1,0,8,0,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63798⟩, True.intro⟩, step63799⟩, True.intro⟩, step63800⟩, True.intro⟩, True.intro⟩, step63801⟩, step63802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30071 : Forces 13 101 9 [1,0,0,8,5,0,3,7,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step30072 : Forces 13 101 9 [1,0,0,0,5,8,3,7,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30073 : Forces 13 101 9 [1,0,0,0,5,0,3,7,8,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30074 : Forces 13 101 9 [1,0,0,0,5,0,3,7,0,8,2,4] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step13832 : Forces 13 101 8 [1,0,0,0,5,0,3,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step30068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30069⟩, step30070⟩, step30071⟩, True.intro⟩, step30072⟩, True.intro⟩, True.intro⟩, step30073⟩, step30074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30075 : Forces 13 101 9 [1,0,0,0,5,0,3,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step117761 : Forces 13 101 11 [1,8,0,0,5,0,3,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187770 : Forces 13 101 12 [1,8,10,0,5,0,3,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step275749 : Forces 13 101 13 [1,8,10,11,5,0,3,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275750 : Forces 13 101 13 [1,8,10,11,5,12,3,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step275751 : Forces 13 101 13 [1,8,10,11,5,0,3,12,7,0,2,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step275752 : Forces 13 101 13 [1,8,10,11,5,0,3,0,7,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187771 : Forces 13 101 12 [1,8,10,11,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275750⟩, True.intro⟩, step275751⟩, True.intro⟩, step275752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187772 : Forces 13 101 12 [1,8,10,0,5,11,3,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step187773 : Forces 13 101 12 [1,8,10,0,5,0,3,11,7,0,2,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step187774 : Forces 13 101 12 [1,8,10,0,5,0,3,0,7,11,2,4] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step117762 : Forces 13 101 11 [1,8,10,0,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step187770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187771⟩, True.intro⟩, step187772⟩, True.intro⟩, step187773⟩, True.intro⟩, step187774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187775 : Forces 13 101 12 [1,8,0,10,5,0,3,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187776 : Forces 13 101 12 [1,8,11,10,5,0,3,0,7,0,2,4] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99062873103186),(1,p 0x193149264a0e4473143988)] ?_
  decide +kernel

theorem step187777 : Forces 13 101 12 [1,8,0,10,5,11,3,0,7,0,2,4] [] Required := by
  refine priced 10003 [(167,p 0xc98a499310712830941442083c618830c2),(833,p 0x64c5249928388418420a2c418820c2),(500,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step187778 : Forces 13 101 12 [1,8,0,10,5,0,3,11,7,0,2,4] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441883c518828c2),(277,p 0xc98a48c520628e4c831441882c518828c2),(1389,p 0x18c6)] ?_
  decide +kernel

theorem step187779 : Forces 13 101 12 [1,8,0,10,5,0,3,0,7,11,2,4] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step117763 : Forces 13 101 11 [1,8,0,10,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step187775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187776⟩, True.intro⟩, True.intro⟩, step187777⟩, True.intro⟩, step187778⟩, True.intro⟩, step187779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187780 : Forces 13 101 12 [1,8,0,0,5,10,3,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275753 : Forces 13 101 13 [1,8,11,0,5,10,3,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275754 : Forces 13 101 13 [1,8,11,12,5,10,3,0,7,0,2,4] [] Required := by
  refine priced 101 [(1,p 0xc98a49931071683094144208),(9,p 0x64c524a928389418420a),(4,p 0x19314926420e)] ?_
  decide +kernel

theorem step275755 : Forces 13 101 13 [1,8,11,0,5,10,3,12,7,0,2,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step275756 : Forces 13 101 13 [1,8,11,0,5,10,3,0,7,12,2,4] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step187781 : Forces 13 101 12 [1,8,11,0,5,10,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275755⟩, True.intro⟩, step275756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187782 : Forces 13 101 12 [1,8,0,11,5,10,3,0,7,0,2,4] [] Required := by
  refine priced 10003 [(167,p 0xc98a499310712830941442083c618830c2),(833,p 0x64c5249928388418420a2c418820c2),(500,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step187783 : Forces 13 101 12 [1,8,0,0,5,10,3,11,7,0,2,4] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step187784 : Forces 13 101 12 [1,8,0,0,5,10,3,0,7,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117764 : Forces 13 101 11 [1,8,0,0,5,10,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step187780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187781⟩, step187782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187783⟩, True.intro⟩, step187784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117765 : Forces 13 101 11 [1,8,0,0,5,0,3,10,7,0,2,4] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117766 : Forces 13 101 11 [1,8,0,0,5,0,3,0,7,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63803 : Forces 13 101 10 [1,8,0,0,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117762⟩, step117763⟩, True.intro⟩, step117764⟩, True.intro⟩, step117765⟩, True.intro⟩, step117766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30076 : Forces 13 101 9 [1,8,0,0,5,0,3,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63803
  decide +kernel

theorem step63804 : Forces 13 101 10 [1,0,8,0,5,0,3,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step187785 : Forces 13 101 12 [1,9,8,0,5,0,3,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187786 : Forces 13 101 12 [1,9,8,11,5,0,3,0,7,0,2,4] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99062873103186),(1,p 0x193149264a0e4473143988)] ?_
  decide +kernel

theorem step275757 : Forces 13 101 13 [1,9,8,0,5,11,3,0,7,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275758 : Forces 13 101 13 [1,9,8,12,5,11,3,0,7,0,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step275759 : Forces 13 101 13 [1,9,8,0,5,11,3,12,7,0,2,4] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step275760 : Forces 13 101 13 [1,9,8,0,5,11,3,0,7,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187787 : Forces 13 101 12 [1,9,8,0,5,11,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step275757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275759⟩, True.intro⟩, step275760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187788 : Forces 13 101 12 [1,9,8,0,5,0,3,11,7,0,2,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step187789 : Forces 13 101 12 [1,9,8,0,5,0,3,0,7,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117767 : Forces 13 101 11 [1,9,8,0,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step187785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187786⟩, True.intro⟩, step187787⟩, True.intro⟩, step187788⟩, True.intro⟩, step187789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63805 : Forces 13 101 10 [1,9,8,0,5,0,3,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117767
  decide +kernel

theorem step63806 : Forces 13 101 10 [1,0,8,9,5,0,3,0,7,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63807 : Forces 13 101 10 [1,0,8,0,5,9,3,0,7,0,2,4] [] Required := by
  refine priced 10004 [(286,p 0x193149325a0e250612828f1c83162882),(285,p 0x193149264a0e250610828f1483122082),(858,p 0xc98a493250710830d14830e1882)] ?_
  decide +kernel

theorem step63808 : Forces 13 101 10 [1,0,8,0,5,0,3,9,7,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63809 : Forces 13 101 10 [1,0,8,0,5,0,3,0,7,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30077 : Forces 13 101 9 [1,0,8,0,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63805⟩, True.intro⟩, step63806⟩, True.intro⟩, step63807⟩, True.intro⟩, step63808⟩, True.intro⟩, step63809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30078 : Forces 13 101 9 [1,0,0,8,5,0,3,0,7,0,2,4] [] Required := by
  refine priced 10001 [(725,p 0x32629264a41c99062873106962882),(145,p 0x32629254941c88e62873105962882),(289,p 0x3262924c941c78e628731058e1882)] ?_
  decide +kernel

theorem step30079 : Forces 13 101 9 [1,0,0,0,5,8,3,0,7,0,2,4] [] Required := by
  refine priced 10006 [(190,p 0x32629264c41c620c2d052679e3882),(239,p 0x32629264c41c5a0c25052679e3882),(571,p 0xc98a49321071a48e1882),(1286,p 0x38a1082)] ?_
  decide +kernel

theorem step30080 : Forces 13 101 9 [1,0,0,0,5,0,3,8,7,0,2,4] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30081 : Forces 13 101 9 [1,0,0,0,5,0,3,0,7,8,2,4] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step13833 : Forces 13 101 8 [1,0,0,0,5,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step30075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30076⟩, step30077⟩, step30078⟩, True.intro⟩, step30079⟩, True.intro⟩, step30080⟩, True.intro⟩, step30081⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
