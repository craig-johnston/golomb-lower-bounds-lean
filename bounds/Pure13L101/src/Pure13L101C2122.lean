import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3847 : Forces 13 101 6 [3,0,0,0,1,0,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step9797 : Forces 13 101 7 [3,5,0,0,1,0,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step9798 : Forces 13 101 7 [3,5,6,0,1,0,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0xcb2c98941544831468c41852082902),(208,p 0xcb2c98941344831468c41852082902),(417,p 0xcb2c94941344831468a41852082902),(1041,p 0x195494a489a318a),(209,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step9799 : Forces 13 101 7 [3,5,0,6,1,0,0,4,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0xcb2c9894154c8314418834618828c2),(357,p 0xcb2c98941344831439882c518828c2),(178,p 0xcb2c94941344831439882c518828c2),(357,p 0xcb2c94941344731439882c518828c2),(1072,p 0x65525291e318c),(178,p 0x64a52839ce)] ?_
  decide +kernel

theorem step9800 : Forces 13 101 7 [3,5,0,0,1,6,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941524e612728f34618830c2),(666,p 0xcb2a9294111ce60e728b1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step9801 : Forces 13 101 7 [3,5,0,0,1,0,6,4,0,0,0,2] [] Required := by
  refine priced 9998 [(538,p 0xcb2c98940c49c992629134518828c2),(154,p 0xcb2c94940a49c890628f2c518828c2),(154,p 0xcb2b94940949c890628d2c518828c2),(308,p 0x196494a478e628b1c318818c2),(461,p 0x19294a0e18c4)] ?_
  decide +kernel

theorem step9802 : Forces 13 101 7 [3,5,0,0,1,0,0,4,6,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0xcb26292314832a92629334618830c2),(60,p 0xcb2629231482a992628f34618830c2),(758,p 0xcb2629231482a990628d2c518828c2),(90,p 0x65729492688c628b24418820c2),(163,p 0xc5ac78c63091c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step21205 : Forces 13 101 8 [3,5,0,0,1,0,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21206 : Forces 13 101 8 [3,5,7,0,1,0,0,4,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8c98941544831478c41852082902),(1,p 0x64c5a8a9294113c73142908)] ?_
  decide +kernel

theorem step21207 : Forces 13 101 8 [3,5,0,7,1,0,0,4,0,6,0,2] [] Required := by
  refine collision 0 2 3 5 8 ?_
  decide +kernel

theorem step21208 : Forces 13 101 8 [3,5,0,0,1,7,0,4,0,6,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step21209 : Forces 13 101 8 [3,5,0,0,1,0,7,4,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8c98940a49c890628f34518828c2),(1,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step21210 : Forces 13 101 8 [3,5,0,0,1,0,0,4,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step164990 : Forces 13 101 11 [3,5,0,0,1,0,0,4,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164991 : Forces 13 101 11 [3,5,10,0,1,0,0,4,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step164992 : Forces 13 101 11 [3,5,0,10,1,0,0,4,0,6,7,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348398 : Forces 13 101 13 [3,5,0,0,1,10,0,4,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348399 : Forces 13 101 13 [3,5,12,0,1,10,0,4,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step348400 : Forces 13 101 13 [3,5,0,12,1,10,0,4,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348401 : Forces 13 101 13 [3,5,0,0,1,10,12,4,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e252612929134518828c2),(2,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348402 : Forces 13 101 13 [3,5,0,0,1,10,0,4,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step252193 : Forces 13 101 12 [3,5,0,0,1,10,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step348398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348399⟩, step348400⟩, True.intro⟩, True.intro⟩, step348401⟩, True.intro⟩, step348402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164993 : Forces 13 101 11 [3,5,0,0,1,10,0,4,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step252193
  decide +kernel

theorem step164994 : Forces 13 101 11 [3,5,0,0,1,0,10,4,0,6,7,2] [] Required := by
  refine priced 10000 [(714,p 0xc98940a49c890628f2c518828c2),(715,p 0x5494a078e628b1c318818c2),(714,p 0x4a5234631458e18c4)] ?_
  decide +kernel

theorem step164995 : Forces 13 101 11 [3,5,0,0,1,0,0,4,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step98902 : Forces 13 101 10 [3,5,0,0,1,0,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step164990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164991⟩, step164992⟩, True.intro⟩, step164993⟩, step164994⟩, True.intro⟩, step164995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48453 : Forces 13 101 9 [3,5,0,0,1,0,0,4,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step98902
  decide +kernel

theorem step21211 : Forces 13 101 8 [3,5,0,0,1,0,0,4,0,6,7,2] [] Required := by
  refine advance 0 2 ?_ step48453
  decide +kernel

theorem step9803 : Forces 13 101 7 [3,5,0,0,1,0,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step21205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21206⟩, step21207⟩, True.intro⟩, step21208⟩, step21209⟩, True.intro⟩, step21210⟩, True.intro⟩, step21211⟩, True.intro⟩
  decide +kernel

theorem step9804 : Forces 13 101 7 [3,5,0,0,1,0,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step3848 : Forces 13 101 6 [3,5,0,0,1,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step9797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9798⟩, step9799⟩, True.intro⟩, step9800⟩, step9801⟩, True.intro⟩, step9802⟩, step9803⟩, step9804⟩, True.intro⟩
  decide +kernel

theorem step9805 : Forces 13 101 7 [3,0,5,0,1,0,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312826990628f1483162882),(1,p 0x1965925282688e628d1083122082),(1,p 0x6594c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step9806 : Forces 13 101 7 [3,6,5,0,1,0,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0xcb2c98941544831468c41852082902),(208,p 0xcb2c98941344831468c41852082902),(417,p 0xcb2c94941344831468a41852082902),(1041,p 0x195494a489a318a),(209,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step9807 : Forces 13 101 7 [3,0,5,6,1,0,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a09a6418a1cc4162882),(1,p 0x6596494a09a2398a18c4122082),(1,p 0x32ca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step9808 : Forces 13 101 7 [3,0,5,0,1,6,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(690,p 0xcb2c98941524e612728d18831a2882),(482,p 0xcb2992941120e610728d14830e1882),(207,p 0x32ca64a501ce70e1882),(345,p 0x65525290e1082)] ?_
  decide +kernel

theorem step9809 : Forces 13 101 7 [3,0,5,0,1,0,6,4,0,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0xcb2c98940c49c99262911c831a2882),(176,p 0xcb2c98940a49c890628f1883162882),(175,p 0xcb2a94940949c890628b14830e1882),(1053,p 0x19294a0e1082)] ?_
  decide +kernel

theorem step9810 : Forces 13 101 7 [3,0,5,0,1,0,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(247,p 0xcb26292314832992628f18831a3082),(123,p 0xcb26292314826992628f18831a3082),(247,p 0xcb26292314826992628f1883162882),(618,p 0x65931492678e628b14830e1882)] ?_
  decide +kernel

theorem step9811 : Forces 13 101 7 [3,0,5,0,1,0,0,4,0,6,0,2] [] Required := by
  refine priced 10002 [(122,p 0xc98b519312832a94629120831a3082),(610,p 0xc98b51931282a890628d1883162882),(975,p 0x3262d44c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step21212 : Forces 13 101 8 [3,0,5,0,1,0,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step98903 : Forces 13 101 10 [3,7,5,0,1,0,0,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98904 : Forces 13 101 10 [3,7,5,9,1,0,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98905 : Forces 13 101 10 [3,7,5,0,1,9,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step252194 : Forces 13 101 12 [3,7,5,0,1,0,9,4,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252195 : Forces 13 101 12 [3,7,5,11,1,0,9,4,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step252196 : Forces 13 101 12 [3,7,5,0,1,11,9,4,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step252197 : Forces 13 101 12 [3,7,5,0,1,0,9,4,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step252198 : Forces 13 101 12 [3,7,5,0,1,0,9,4,0,11,6,2] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0524e44831468a41852082902),(1333,p 0x264a503c63142908),(667,p 0x4a523463142908)] ?_
  decide +kernel

theorem step164996 : Forces 13 101 11 [3,7,5,0,1,0,9,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step252194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252195⟩, True.intro⟩, step252196⟩, True.intro⟩, True.intro⟩, step252197⟩, step252198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98906 : Forces 13 101 10 [3,7,5,0,1,0,9,4,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step164996
  decide +kernel

theorem step98907 : Forces 13 101 10 [3,7,5,0,1,0,0,4,9,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a4174c931478c41862082902),(1,p 0x19314918a4134c831468a41852082902),(2,p 0x19314918a4134c831468a41852082102),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step98908 : Forces 13 101 10 [3,7,5,0,1,0,0,4,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step48454 : Forces 13 101 9 [3,7,5,0,1,0,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step98903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98904⟩, True.intro⟩, step98905⟩, step98906⟩, True.intro⟩, step98907⟩, step98908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21213 : Forces 13 101 8 [3,7,5,0,1,0,0,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step48454
  decide +kernel

theorem step21214 : Forces 13 101 8 [3,0,5,7,1,0,0,4,0,0,6,2] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step21215 : Forces 13 101 8 [3,0,5,0,1,7,0,4,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step21216 : Forces 13 101 8 [3,0,5,0,1,0,7,4,0,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0x32c98940a49c890628d1883162882),(715,p 0x32a92940949c890628b14830e1882),(1428,p 0x1084)] ?_
  decide +kernel

theorem step21217 : Forces 13 101 8 [3,0,5,0,1,0,0,4,7,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x32629231482a990628d1883162882),(227,p 0x1929492688c62891083122082),(228,p 0x44f18c50e1882)] ?_
  decide +kernel

theorem step21218 : Forces 13 101 8 [3,0,5,0,1,0,0,4,0,7,6,2] [] Required := by
  refine priced 10004 [(156,p 0x1931282a990628d1883162882),(782,p 0x1931282a890628d1883162882),(156,p 0x15252822890628b14830e1882),(469,p 0x44f18c50e1882)] ?_
  decide +kernel

theorem step9812 : Forces 13 101 7 [3,0,5,0,1,0,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step21212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21213⟩, True.intro⟩, step21214⟩, True.intro⟩, step21215⟩, step21216⟩, True.intro⟩, step21217⟩, step21218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3849 : Forces 13 101 6 [3,0,5,0,1,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step9805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9806⟩, True.intro⟩, step9807⟩, True.intro⟩, step9808⟩, step9809⟩, True.intro⟩, step9810⟩, step9811⟩, step9812⟩, True.intro⟩
  decide +kernel

theorem step3850 : Forces 13 101 6 [3,0,0,5,1,0,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1965931282a99062883106962882),(527,p 0x196592d282689062873105962882),(526,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step3851 : Forces 13 101 6 [3,0,0,0,1,5,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(170,p 0x1965931283251cc28e52279a3082),(512,p 0x1965931282a51cc24e52269a3082),(57,p 0x1965931282649cc20e51a58e1882),(56,p 0x195494a438a1082),(1307,p 0x64a52838a1082),(114,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step3852 : Forces 13 101 6 [3,0,0,0,1,0,5,4,0,0,0,2] [] Required := by
  refine priced 9999 [(96,p 0x19659312818939524c52289e3882),(577,p 0x19659312818939324c5227962882),(48,p 0x19655292814939120c51e5962882),(48,p 0x19655252812939120c5165922082),(1106,p 0x64a52838a1082),(240,p 0x5ca52838a1082),(433,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3853 : Forces 13 101 6 [3,0,0,0,1,0,0,4,5,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step3854 : Forces 13 101 6 [3,0,0,0,1,0,0,4,0,5,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a32625055120c51e6962882),(769,p 0x19316a2a4a5044f1cc51638e1882),(770,p 0xb5ac1084)] ?_
  decide +kernel

theorem step9813 : Forces 13 101 7 [3,0,0,0,1,0,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step48455 : Forces 13 101 9 [3,6,0,0,1,0,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164997 : Forces 13 101 11 [3,6,8,0,1,0,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164998 : Forces 13 101 11 [3,6,8,10,1,0,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step348403 : Forces 13 101 13 [3,6,8,0,1,10,0,4,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348404 : Forces 13 101 13 [3,6,8,12,1,10,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348405 : Forces 13 101 13 [3,6,8,0,1,10,12,4,0,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949488c41862083102),(1818,p 0x194c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step348406 : Forces 13 101 13 [3,6,8,0,1,10,0,4,12,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939478c41862082902),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step348407 : Forces 13 101 13 [3,6,8,0,1,10,0,4,0,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252199 : Forces 13 101 12 [3,6,8,0,1,10,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step348403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348404⟩, True.intro⟩, True.intro⟩, step348405⟩, True.intro⟩, step348406⟩, step348407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164999 : Forces 13 101 11 [3,6,8,0,1,10,0,4,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step252199
  decide +kernel

theorem step165000 : Forces 13 101 11 [3,6,8,0,1,0,10,4,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step165001 : Forces 13 101 11 [3,6,8,0,1,0,0,4,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step165002 : Forces 13 101 11 [3,6,8,0,1,0,0,4,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98909 : Forces 13 101 10 [3,6,8,0,1,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step164997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164998⟩, True.intro⟩, step164999⟩, step165000⟩, True.intro⟩, step165001⟩, step165002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48456 : Forces 13 101 9 [3,6,8,0,1,0,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98909
  decide +kernel

theorem step48457 : Forces 13 101 9 [3,6,0,8,1,0,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 9 ?_
  decide +kernel

theorem step48458 : Forces 13 101 9 [3,6,0,0,1,8,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step165003 : Forces 13 101 11 [3,6,0,0,1,0,8,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252200 : Forces 13 101 12 [3,6,10,0,1,0,8,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252201 : Forces 13 101 12 [3,6,10,11,1,0,8,4,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step252202 : Forces 13 101 12 [3,6,10,0,1,11,8,4,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step252203 : Forces 13 101 12 [3,6,10,0,1,0,8,4,11,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252204 : Forces 13 101 12 [3,6,10,0,1,0,8,4,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step165004 : Forces 13 101 11 [3,6,10,0,1,0,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step252200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252201⟩, True.intro⟩, step252202⟩, True.intro⟩, True.intro⟩, step252203⟩, step252204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165005 : Forces 13 101 11 [3,6,0,10,1,0,8,4,0,0,5,2] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165006 : Forces 13 101 11 [3,6,0,0,1,10,8,4,0,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step165007 : Forces 13 101 11 [3,6,0,0,1,0,8,4,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step252205 : Forces 13 101 12 [3,6,0,0,1,0,8,4,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252206 : Forces 13 101 12 [3,6,11,0,1,0,8,4,0,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step252207 : Forces 13 101 12 [3,6,0,11,1,0,8,4,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step252208 : Forces 13 101 12 [3,6,0,0,1,11,8,4,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step252209 : Forces 13 101 12 [3,6,0,0,1,0,8,4,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step165008 : Forces 13 101 11 [3,6,0,0,1,0,8,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step252205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252206⟩, step252207⟩, True.intro⟩, step252208⟩, True.intro⟩, True.intro⟩, step252209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98910 : Forces 13 101 10 [3,6,0,0,1,0,8,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step165003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165004⟩, step165005⟩, True.intro⟩, step165006⟩, True.intro⟩, True.intro⟩, step165007⟩, step165008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48459 : Forces 13 101 9 [3,6,0,0,1,0,8,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98910
  decide +kernel

theorem step48460 : Forces 13 101 9 [3,6,0,0,1,0,0,4,8,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step165009 : Forces 13 101 11 [3,6,0,0,1,0,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step165010 : Forces 13 101 11 [3,6,10,0,1,0,0,4,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step165011 : Forces 13 101 11 [3,6,0,10,1,0,0,4,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348408 : Forces 13 101 13 [3,6,0,0,1,10,0,4,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348409 : Forces 13 101 13 [3,6,12,0,1,10,0,4,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step348410 : Forces 13 101 13 [3,6,0,12,1,10,0,4,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348411 : Forces 13 101 13 [3,6,0,0,1,10,12,4,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e252612929134518828c2),(2,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348412 : Forces 13 101 13 [3,6,0,0,1,10,0,4,12,8,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d2c518828c2),(715,p 0x1320e610728d2c318818c2)] ?_
  decide +kernel

theorem step252210 : Forces 13 101 12 [3,6,0,0,1,10,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step348408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348409⟩, step348410⟩, True.intro⟩, True.intro⟩, step348411⟩, True.intro⟩, step348412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165012 : Forces 13 101 11 [3,6,0,0,1,10,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step252210
  decide +kernel

theorem step165013 : Forces 13 101 11 [3,6,0,0,1,0,10,4,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c992629134518828c2),(2,p 0x4c94a068c628b1c318818c2),(2,p 0x4a5234631458e18c4)] ?_
  decide +kernel

theorem step165014 : Forces 13 101 11 [3,6,0,0,1,0,0,4,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step98911 : Forces 13 101 10 [3,6,0,0,1,0,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step165009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165010⟩, step165011⟩, True.intro⟩, step165012⟩, step165013⟩, True.intro⟩, step165014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48461 : Forces 13 101 9 [3,6,0,0,1,0,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step98911
  decide +kernel

theorem step21219 : Forces 13 101 8 [3,6,0,0,1,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step48455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48456⟩, step48457⟩, True.intro⟩, step48458⟩, step48459⟩, True.intro⟩, step48460⟩, step48461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9814 : Forces 13 101 7 [3,6,0,0,1,0,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21219
  decide +kernel

theorem step48462 : Forces 13 101 9 [3,0,6,0,1,0,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step98912 : Forces 13 101 10 [3,8,6,0,1,0,0,4,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98913 : Forces 13 101 10 [3,8,6,9,1,0,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step98914 : Forces 13 101 10 [3,8,6,0,1,9,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1964c4a0b92730939488c41862083102),(384,p 0x1964c4a0a92730939478c41852082902),(193,p 0x194c94a088e73073942908),(1346,p 0x5294)] ?_
  decide +kernel

theorem step165015 : Forces 13 101 11 [3,8,6,0,1,0,9,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165016 : Forces 13 101 11 [3,8,6,10,1,0,9,4,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165017 : Forces 13 101 11 [3,8,6,0,1,10,9,4,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step165018 : Forces 13 101 11 [3,8,6,0,1,0,9,4,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step165019 : Forces 13 101 11 [3,8,6,0,1,0,9,4,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98915 : Forces 13 101 10 [3,8,6,0,1,0,9,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step165015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165016⟩, True.intro⟩, step165017⟩, True.intro⟩, True.intro⟩, step165018⟩, step165019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98916 : Forces 13 101 10 [3,8,6,0,1,0,0,4,9,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x19314918a4174c931478c41862082902),(1,p 0x19314918a4134c831468a41852082902),(2,p 0x19314918a4134c831468a41852082102),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step98917 : Forces 13 101 10 [3,8,6,0,1,0,0,4,0,9,5,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step48463 : Forces 13 101 9 [3,8,6,0,1,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step98912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98913⟩, True.intro⟩, step98914⟩, step98915⟩, True.intro⟩, step98916⟩, step98917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48464 : Forces 13 101 9 [3,0,6,8,1,0,0,4,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48465 : Forces 13 101 9 [3,0,6,0,1,8,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98941524e612728f18831a2882),(161,p 0x32c98941524e612728d1883162882),(322,p 0x32c98941320e610728d1883162882),(646,p 0xca64a5044739839ca14840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step48466 : Forces 13 101 9 [3,0,6,0,1,0,8,4,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x32c98940c49c992628f1883162882),(384,p 0x32c98940a49c890628f1883162882),(385,p 0x194c94a0890628b14830e1882),(384,p 0xa5281084)] ?_
  decide +kernel

theorem step48467 : Forces 13 101 9 [3,0,6,0,1,0,0,4,8,0,5,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48468 : Forces 13 101 9 [3,0,6,0,1,0,0,4,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step21220 : Forces 13 101 8 [3,0,6,0,1,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step48462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48463⟩, True.intro⟩, step48464⟩, True.intro⟩, step48465⟩, step48466⟩, True.intro⟩, step48467⟩, step48468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9815 : Forces 13 101 7 [3,0,6,0,1,0,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21220
  decide +kernel

theorem step9816 : Forces 13 101 7 [3,0,0,6,1,0,0,4,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9817 : Forces 13 101 7 [3,0,0,0,1,6,0,4,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9818 : Forces 13 101 7 [3,0,0,0,1,0,6,4,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x659312818939324c52279a2882),(1429,p 0xa52838a1082),(714,p 0x1084)] ?_
  decide +kernel

theorem step9819 : Forces 13 101 7 [3,0,0,0,1,0,0,4,6,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x64c52462905d524c51e6962882),(334,p 0x64c52462904d320c51e5962882),(333,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step9820 : Forces 13 101 7 [3,0,0,0,1,0,0,4,0,6,5,2] [] Required := by
  refine priced 9998 [(784,p 0x32625055120c51e6962882),(196,p 0x3262504d120c51a58e1882),(196,p 0x264a5044d18c51638e1882),(589,p 0x1134631438a1082)] ?_
  decide +kernel

theorem step3855 : Forces 13 101 6 [3,0,0,0,1,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step9813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9814⟩, step9815⟩, step9816⟩, True.intro⟩, step9817⟩, step9818⟩, True.intro⟩, step9819⟩, step9820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1298 : Forces 13 101 5 [3,0,0,0,1,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step3847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3848⟩, step3849⟩, step3850⟩, True.intro⟩, step3851⟩, step3852⟩, True.intro⟩, step3853⟩, step3854⟩, step3855⟩, True.intro⟩
  decide +kernel

theorem step1299 : Forces 13 101 5 [3,0,0,0,1,0,0,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x32c98a49955324c51e69a2882),(1,p 0x32c98a4934cf1cc51658e1882),(2,p 0xb5ac1084)] ?_
  decide +kernel

theorem step1300 : Forces 13 101 5 [3,0,0,0,1,0,0,0,0,4,0,2] [] Required := by
  refine priced 9999 [(563,p 0x3262d465955120c51e6962882),(188,p 0x3262d465955120c51e5962882),(47,p 0x3262d45d344f1cc51a38e1882),(610,p 0x3262d455344f1cc51638e1882),(47,p 0x3262d455144f1cc51638e1882),(141,p 0x3262d455144d18c51638e1882),(47,p 0x3262d45513cd18c51638e1882),(94,p 0x19316a2279a318a10840a1082),(117,p 0xa1082)] ?_
  decide +kernel

theorem step3856 : Forces 13 101 6 [3,0,0,0,1,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step21221 : Forces 13 101 8 [3,5,0,0,1,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
