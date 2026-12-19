import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11780 : Forces 13 101 8 [1,0,6,0,2,0,4,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11781 : Forces 13 101 8 [1,7,6,0,2,0,4,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11782 : Forces 13 101 8 [1,0,6,7,2,0,4,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step11783 : Forces 13 101 8 [1,0,6,0,2,7,4,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x32caa4a0e250612828f1c83162882),(1041,p 0x195d3250710830b14830e1882),(417,p 0xcaa890838910830e1882),(208,p 0x55321080e1882)] ?_
  decide +kernel

theorem step57087 : Forces 13 101 10 [1,0,6,0,2,0,4,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step263919 : Forces 13 101 13 [1,9,6,0,2,0,4,7,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step263920 : Forces 13 101 13 [1,9,6,12,2,0,4,7,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step263921 : Forces 13 101 13 [1,9,6,0,2,12,4,7,0,0,5,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step263922 : Forces 13 101 13 [1,9,6,0,2,0,4,7,12,0,5,3] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step354029 : Forces 13 101 14 [1,9,6,0,2,0,4,7,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step354030 : Forces 13 101 14 [1,9,6,13,2,0,4,7,0,12,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step354031 : Forces 13 101 14 [1,9,6,0,2,13,4,7,0,12,5,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step354032 : Forces 13 101 14 [1,9,6,0,2,0,4,7,13,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263923 : Forces 13 101 13 [1,9,6,0,2,0,4,7,0,12,5,3] [] Required := by
  refine splitGap ?_ step354029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354030⟩, True.intro⟩, step354031⟩, True.intro⟩, True.intro⟩, step354032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175987 : Forces 13 101 12 [1,9,6,0,2,0,4,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step263919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263920⟩, True.intro⟩, step263921⟩, True.intro⟩, True.intro⟩, step263922⟩, step263923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109246 : Forces 13 101 11 [1,9,6,0,2,0,4,7,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step175987
  decide +kernel

theorem step57088 : Forces 13 101 10 [1,9,6,0,2,0,4,7,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step109246
  decide +kernel

theorem step57089 : Forces 13 101 10 [1,0,6,9,2,0,4,7,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step57090 : Forces 13 101 10 [1,0,6,0,2,9,4,7,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step57091 : Forces 13 101 10 [1,0,6,0,2,0,4,7,9,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step109247 : Forces 13 101 11 [1,0,6,0,2,0,4,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109248 : Forces 13 101 11 [1,10,6,0,2,0,4,7,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step109249 : Forces 13 101 11 [1,0,6,10,2,0,4,7,0,9,5,3] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step109250 : Forces 13 101 11 [1,0,6,0,2,10,4,7,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step109251 : Forces 13 101 11 [1,0,6,0,2,0,4,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step57092 : Forces 13 101 10 [1,0,6,0,2,0,4,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step109247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109248⟩, True.intro⟩, step109249⟩, True.intro⟩, step109250⟩, True.intro⟩, True.intro⟩, step109251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26004 : Forces 13 101 9 [1,0,6,0,2,0,4,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step57087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57088⟩, True.intro⟩, step57089⟩, True.intro⟩, step57090⟩, True.intro⟩, True.intro⟩, step57091⟩, step57092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11784 : Forces 13 101 8 [1,0,6,0,2,0,4,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26004
  decide +kernel

theorem step57093 : Forces 13 101 10 [1,0,6,0,2,0,4,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step175988 : Forces 13 101 12 [1,9,6,0,2,0,4,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175989 : Forces 13 101 12 [1,9,6,11,2,0,4,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step175990 : Forces 13 101 12 [1,9,6,0,2,11,4,0,7,0,5,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step175991 : Forces 13 101 12 [1,9,6,0,2,0,4,11,7,0,5,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step175992 : Forces 13 101 12 [1,9,6,0,2,0,4,0,7,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step109252 : Forces 13 101 11 [1,9,6,0,2,0,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step175988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175989⟩, True.intro⟩, step175990⟩, True.intro⟩, step175991⟩, True.intro⟩, step175992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57094 : Forces 13 101 10 [1,9,6,0,2,0,4,0,7,0,5,3] [] Required := by
  refine advance 0 2 ?_ step109252
  decide +kernel

theorem step57095 : Forces 13 101 10 [1,0,6,9,2,0,4,0,7,0,5,3] [] Required := by
  refine priced 40 [(1,p 0xc98a499310726498a1cc4162882),(2,p 0xc98a495250722418a1cc4162882),(1,p 0x64c524992839120c5161882),(1,p 0x64a524992838f1cc50e1882),(1,p 0x64a524890838f1cc50e1882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step57096 : Forces 13 101 10 [1,0,6,0,2,9,4,0,7,0,5,3] [] Required := by
  refine priced 10000 [(217,p 0x193149325a0e250612828f1c831a3082),(218,p 0x19314932520e250612828f1c831a3082),(217,p 0x19314932520e250612828f1c83162882),(652,p 0x192d4926420e14840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step57097 : Forces 13 101 10 [1,0,6,0,2,0,4,9,7,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step57098 : Forces 13 101 10 [1,0,6,0,2,0,4,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26005 : Forces 13 101 9 [1,0,6,0,2,0,4,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step57093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57094⟩, True.intro⟩, step57095⟩, True.intro⟩, step57096⟩, True.intro⟩, step57097⟩, True.intro⟩, step57098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11785 : Forces 13 101 8 [1,0,6,0,2,0,4,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step26005
  decide +kernel

theorem step57099 : Forces 13 101 10 [1,0,6,0,2,0,4,0,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step57100 : Forces 13 101 10 [1,9,6,0,2,0,4,0,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step57101 : Forces 13 101 10 [1,0,6,9,2,0,4,0,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step57102 : Forces 13 101 10 [1,0,6,0,2,9,4,0,0,7,5,3] [] Required := by
  refine collision 4 7 9 12 15 ?_
  decide +kernel

theorem step109253 : Forces 13 101 11 [1,0,6,0,2,0,4,9,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step406410 : Forces 13 101 15 [1,10,6,0,2,0,4,9,0,7,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406411 : Forces 13 101 15 [1,10,6,14,2,0,4,9,0,7,5,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step406412 : Forces 13 101 15 [1,10,6,0,2,14,4,9,0,7,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step406413 : Forces 13 101 15 [1,10,6,0,2,0,4,9,14,7,5,3] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step354033 : Forces 13 101 14 [1,10,6,0,2,0,4,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step406410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406411⟩, True.intro⟩, step406412⟩, True.intro⟩, True.intro⟩, step406413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263924 : Forces 13 101 13 [1,10,6,0,2,0,4,9,0,7,5,3] [] Required := by
  refine advance 6 8 ?_ step354033
  decide +kernel

theorem step175993 : Forces 13 101 12 [1,10,6,0,2,0,4,9,0,7,5,3] [] Required := by
  refine advance 9 11 ?_ step263924
  decide +kernel

theorem step109254 : Forces 13 101 11 [1,10,6,0,2,0,4,9,0,7,5,3] [] Required := by
  refine advance 0 2 ?_ step175993
  decide +kernel

theorem step109255 : Forces 13 101 11 [1,0,6,10,2,0,4,9,0,7,5,3] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step109256 : Forces 13 101 11 [1,0,6,0,2,10,4,9,0,7,5,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109257 : Forces 13 101 11 [1,0,6,0,2,0,4,9,10,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step57103 : Forces 13 101 10 [1,0,6,0,2,0,4,9,0,7,5,3] [] Required := by
  refine splitGap ?_ step109253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109254⟩, True.intro⟩, step109255⟩, True.intro⟩, step109256⟩, True.intro⟩, True.intro⟩, step109257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57104 : Forces 13 101 10 [1,0,6,0,2,0,4,0,9,7,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step26006 : Forces 13 101 9 [1,0,6,0,2,0,4,0,0,7,5,3] [] Required := by
  refine splitGap ?_ step57099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57100⟩, True.intro⟩, step57101⟩, True.intro⟩, step57102⟩, True.intro⟩, step57103⟩, step57104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11786 : Forces 13 101 8 [1,0,6,0,2,0,4,0,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step26006
  decide +kernel

theorem step4992 : Forces 13 101 7 [1,0,6,0,2,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11781⟩, True.intro⟩, step11782⟩, True.intro⟩, step11783⟩, True.intro⟩, step11784⟩, step11785⟩, step11786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4993 : Forces 13 101 7 [1,0,0,6,2,0,4,0,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step4994 : Forces 13 101 7 [1,0,0,0,2,6,4,0,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step11787 : Forces 13 101 8 [1,0,0,0,2,0,4,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step11788 : Forces 13 101 8 [1,7,0,0,2,0,4,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11789 : Forces 13 101 8 [1,0,7,0,2,0,4,6,0,0,5,3] [] Required := by
  refine priced 10000 [(678,p 0x32c98940c49c99262911c83162882),(85,p 0x32a92940949c890628f1483162882),(84,p 0x194c94a0890628b14830e1882),(1272,p 0x294a0a1082),(508,p 0xa1082)] ?_
  decide +kernel

theorem step11790 : Forces 13 101 8 [1,0,0,7,2,0,4,6,0,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x32c98940a49c99062883106962882),(527,p 0x32c96940949c89062873105962882)] ?_
  decide +kernel

theorem step11791 : Forces 13 101 8 [1,0,0,0,2,7,4,6,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step11792 : Forces 13 101 8 [1,0,0,0,2,0,4,6,7,0,5,3] [] Required := by
  refine priced 10005 [(104,p 0x326292314818a39930c52699e3882),(209,p 0x326292314818a39324c51e5962882),(416,p 0x19314918a41320c51e5962882),(209,p 0x19314918a41320c5165962882)] ?_
  decide +kernel

theorem step11793 : Forces 13 101 8 [1,0,0,0,2,0,4,6,0,7,5,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939324c5227962882),(238,p 0xf18c51638a1082),(1905,p 0x38a1082)] ?_
  decide +kernel

theorem step4995 : Forces 13 101 7 [1,0,0,0,2,0,4,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11788⟩, step11789⟩, step11790⟩, True.intro⟩, step11791⟩, True.intro⟩, True.intro⟩, step11792⟩, step11793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11794 : Forces 13 101 8 [1,0,0,0,2,0,4,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step11795 : Forces 13 101 8 [1,7,0,0,2,0,4,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11796 : Forces 13 101 8 [1,0,7,0,2,0,4,0,6,0,5,3] [] Required := by
  refine priced 10000 [(312,p 0x32629264b41c992628f1c83162882),(313,p 0x3262925ca41c992628f1c83162882),(625,p 0x3262924c941c78e628b14830e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step11797 : Forces 13 101 8 [1,0,0,7,2,0,4,0,6,0,5,3] [] Required := by
  refine priced 10004 [(60,p 0x32629264c41cc98628a31079e3882),(44,p 0x32629264b41c992628831079e3882),(709,p 0x32629264941c99062873105962882),(229,p 0x3262924c941c78e62873105962882),(625,p 0x294a0a1082)] ?_
  decide +kernel

theorem step11798 : Forces 13 101 8 [1,0,0,0,2,7,4,0,6,0,5,3] [] Required := by
  refine priced 10002 [(335,p 0x32629264c41c620c31052679e3882),(117,p 0x32629254941c4a0c25051e79e3882),(525,p 0xc98a49321071e38e1882),(1239,p 0x38a1082)] ?_
  decide +kernel

theorem step11799 : Forces 13 101 8 [1,0,0,0,2,0,4,7,6,0,5,3] [] Required := by
  refine priced 9999 [(667,p 0x326292314818a39324c5227962882),(166,p 0x326292314818a39324c5165962882),(1167,p 0x38a1082)] ?_
  decide +kernel

theorem step11800 : Forces 13 101 8 [1,0,0,0,2,0,4,0,6,7,5,3] [] Required := by
  refine priced 10003 [(93,p 0xc94839320c51e5962882),(463,p 0xc92839320c51e5962882),(92,p 0xa92838f1cc51e5962882),(278,p 0x992838f1cc51e58e1882),(926,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step4996 : Forces 13 101 7 [1,0,0,0,2,0,4,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step11794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11795⟩, step11796⟩, step11797⟩, True.intro⟩, step11798⟩, True.intro⟩, step11799⟩, True.intro⟩, step11800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11801 : Forces 13 101 8 [1,0,0,0,2,0,4,0,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step11802 : Forces 13 101 8 [1,7,0,0,2,0,4,0,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11803 : Forces 13 101 8 [1,0,7,0,2,0,4,0,0,6,5,3] [] Required := by
  refine priced 10000 [(714,p 0x1964b41c890628f1483162882),(715,p 0x1544841c78e628b10830e1882),(357,p 0x55121071e398a14840e1882)] ?_
  decide +kernel

theorem step11804 : Forces 13 101 8 [1,0,0,7,2,0,4,0,0,6,5,3] [] Required := by
  refine priced 10000 [(769,p 0x195ca41c89062883106962882),(160,p 0x1954941c78e62873105962882),(161,p 0x194c841c78e628731058e1882),(64,p 0x1944841c78e628731038a1082),(897,p 0x1321080a1082)] ?_
  decide +kernel

theorem step11805 : Forces 13 101 8 [1,0,0,0,2,7,4,0,0,6,5,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step11806 : Forces 13 101 8 [1,0,0,0,2,0,4,7,0,6,5,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step11807 : Forces 13 101 8 [1,0,0,0,2,0,4,0,7,6,5,3] [] Required := by
  refine priced 10003 [(93,p 0xc94839320c51e5962882),(463,p 0xc92839320c51e5962882),(92,p 0xa92838f1cc51e5962882),(278,p 0x992838f1cc51e58e1882),(926,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step4997 : Forces 13 101 7 [1,0,0,0,2,0,4,0,0,6,5,3] [] Required := by
  refine splitGap ?_ step11801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11802⟩, step11803⟩, step11804⟩, True.intro⟩, step11805⟩, True.intro⟩, step11806⟩, step11807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1832 : Forces 13 101 6 [1,0,0,0,2,0,0,4,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
