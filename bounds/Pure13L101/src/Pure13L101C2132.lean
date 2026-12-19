import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21271 : Forces 13 101 8 [4,0,6,0,1,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step48574 : Forces 13 101 9 [4,7,6,0,1,0,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step48575 : Forces 13 101 9 [4,7,6,8,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step48576 : Forces 13 101 9 [4,7,6,0,1,8,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x32cb2990730839478c41862082902),(2500,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step99148 : Forces 13 101 10 [4,7,6,0,1,0,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99149 : Forces 13 101 10 [4,7,6,9,1,0,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step99150 : Forces 13 101 10 [4,7,6,0,1,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step99151 : Forces 13 101 10 [4,7,6,0,1,0,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step165229 : Forces 13 101 11 [4,7,6,0,1,0,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step165230 : Forces 13 101 11 [4,7,6,10,1,0,8,0,9,0,3,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165231 : Forces 13 101 11 [4,7,6,0,1,10,8,0,9,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step165232 : Forces 13 101 11 [4,7,6,0,1,0,8,10,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165233 : Forces 13 101 11 [4,7,6,0,1,0,8,0,9,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step99152 : Forces 13 101 10 [4,7,6,0,1,0,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step165229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165230⟩, True.intro⟩, step165231⟩, True.intro⟩, step165232⟩, True.intro⟩, step165233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99153 : Forces 13 101 10 [4,7,6,0,1,0,8,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x32990838f1cc5162906),(1666,p 0x9a2420e3463142908),(1667,p 0x4210)] ?_
  decide +kernel

theorem step48577 : Forces 13 101 9 [4,7,6,0,1,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step99148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99149⟩, True.intro⟩, step99150⟩, True.intro⟩, step99151⟩, step99152⟩, step99153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99154 : Forces 13 101 10 [4,7,6,0,1,0,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step99155 : Forces 13 101 10 [4,7,6,9,1,0,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step99156 : Forces 13 101 10 [4,7,6,0,1,9,0,8,0,0,3,2] [] Required := by
  refine priced 9997 [(196,p 0x1964c4a0992730939478c41862083102),(588,p 0x1964b4a0990730839468c41852082902),(392,p 0x65325282239cc1ce5162906),(2353,p 0x5494a439ce)] ?_
  decide +kernel

theorem step99157 : Forces 13 101 10 [4,7,6,0,1,0,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step99158 : Forces 13 101 10 [4,7,6,0,1,0,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step99159 : Forces 13 101 10 [4,7,6,0,1,0,0,8,0,9,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98941544831468c41852082902),(527,p 0xc94941344831468a41852082902),(1052,p 0x94a489a318a)] ?_
  decide +kernel

theorem step48578 : Forces 13 101 9 [4,7,6,0,1,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step99154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99155⟩, True.intro⟩, step99156⟩, step99157⟩, True.intro⟩, step99158⟩, step99159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48579 : Forces 13 101 9 [4,7,6,0,1,0,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x3262926554c931478c41862082902),(1,p 0xc98a4934cf1cc5162906)] ?_
  decide +kernel

theorem step48580 : Forces 13 101 9 [4,7,6,0,1,0,0,0,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step21272 : Forces 13 101 8 [4,7,6,0,1,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48575⟩, True.intro⟩, step48576⟩, step48577⟩, step48578⟩, step48579⟩, step48580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21273 : Forces 13 101 8 [4,0,6,7,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step21274 : Forces 13 101 8 [4,0,6,0,1,7,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(444,p 0x65965324e612728f18831a2882),(223,p 0x65965320e610728d1883162882),(222,p 0x6594d120e610728d14830e1882),(667,p 0x1955344739839ca14840e1882),(666,p 0x1084)] ?_
  decide +kernel

theorem step48581 : Forces 13 101 9 [4,0,6,0,1,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step99160 : Forces 13 101 10 [4,8,6,0,1,0,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99161 : Forces 13 101 10 [4,8,6,9,1,0,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step99162 : Forces 13 101 10 [4,8,6,0,1,9,7,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x19659290712830941488e41862083102),(2,p 0x6534c841c2908),(3,p 0x65344841c2908),(6,p 0x4a52)] ?_
  decide +kernel

theorem step165234 : Forces 13 101 11 [4,8,6,0,1,0,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165235 : Forces 13 101 11 [4,8,6,10,1,0,7,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step165236 : Forces 13 101 11 [4,8,6,0,1,10,7,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step165237 : Forces 13 101 11 [4,8,6,0,1,0,7,9,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165238 : Forces 13 101 11 [4,8,6,0,1,0,7,9,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0xc92940f1cc5162906),(1,p 0xa92940f1cc5162906)] ?_
  decide +kernel

theorem step99163 : Forces 13 101 10 [4,8,6,0,1,0,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step165234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165235⟩, True.intro⟩, step165236⟩, True.intro⟩, True.intro⟩, step165237⟩, step165238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99164 : Forces 13 101 10 [4,8,6,0,1,0,7,0,9,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x193149325a0e4c931478e41862082902),(953,p 0x64b524992838f1cc5162906)] ?_
  decide +kernel

theorem step99165 : Forces 13 101 10 [4,8,6,0,1,0,7,0,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step48582 : Forces 13 101 9 [4,8,6,0,1,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step99160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99161⟩, True.intro⟩, step99162⟩, True.intro⟩, step99163⟩, step99164⟩, step99165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48583 : Forces 13 101 9 [4,0,6,8,1,0,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48584 : Forces 13 101 9 [4,0,6,0,1,8,7,0,0,0,3,2] [] Required := by
  refine priced 10000 [(510,p 0x32cb2520e250612828f1c831a3082),(204,p 0x19653210710830b14830e1882),(204,p 0xcb2990838910830e1882),(817,p 0xca6990838910830e1882)] ?_
  decide +kernel

theorem step48585 : Forces 13 101 9 [4,0,6,0,1,0,7,8,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32c98940c49c992628f1c83162882),(2,p 0x195494a078e628b14830e1882)] ?_
  decide +kernel

theorem step48586 : Forces 13 101 9 [4,0,6,0,1,0,7,0,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48587 : Forces 13 101 9 [4,0,6,0,1,0,7,0,0,8,3,2] [] Required := by
  refine priced 10000 [(588,p 0x1964b41c890628f1883162882),(588,p 0x194c841c78e628b14830e1882),(589,p 0x4d121071e398a14840e1882),(588,p 0x84201084)] ?_
  decide +kernel

theorem step21275 : Forces 13 101 8 [4,0,6,0,1,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48582⟩, True.intro⟩, step48583⟩, True.intro⟩, step48584⟩, True.intro⟩, step48585⟩, step48586⟩, step48587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21276 : Forces 13 101 8 [4,0,6,0,1,0,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(286,p 0x65931282e992628f1883162882),(571,p 0x659312826890628d1883162882),(572,p 0x194c94a089e398a14840e1882),(285,p 0x739c1084)] ?_
  decide +kernel

theorem step21277 : Forces 13 101 8 [4,0,6,0,1,0,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0x64c524cb2992628f18831a3082),(123,p 0x64c524ca6992628f18831a3082),(247,p 0x64c524ca6992628f1883162882),(618,p 0x64c5249a678e628b14830e1882)] ?_
  decide +kernel

theorem step21278 : Forces 13 101 8 [4,0,6,0,1,0,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x329a278e628b14830e1882),(833,p 0x2a8a278e628b14830e1882)] ?_
  decide +kernel

theorem step9844 : Forces 13 101 7 [4,0,6,0,1,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21272⟩, True.intro⟩, step21273⟩, True.intro⟩, step21274⟩, step21275⟩, step21276⟩, step21277⟩, step21278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9845 : Forces 13 101 7 [4,0,0,6,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(67,p 0xcb2ca699062883106962882),(803,p 0xcb2ca699062873105962882),(66,p 0xcb2aa689062873105962882),(168,p 0xcb29a278e62863105962882),(133,p 0x314a2289e398a18c40a1082)] ?_
  decide +kernel

theorem step9846 : Forces 13 101 7 [4,0,0,0,1,6,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0xcb2caa49cc24e51e69a2882),(385,p 0xca689e39cc1ce51638e1882),(384,p 0x65344739c38a1082),(770,p 0x1084)] ?_
  decide +kernel

theorem step21279 : Forces 13 101 8 [4,0,0,0,1,0,6,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step48588 : Forces 13 101 9 [4,7,0,0,1,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step99166 : Forces 13 101 10 [4,7,8,0,1,0,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99167 : Forces 13 101 10 [4,7,8,9,1,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step99168 : Forces 13 101 10 [4,7,8,0,1,9,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step99169 : Forces 13 101 10 [4,7,8,0,1,0,6,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step99170 : Forces 13 101 10 [4,7,8,0,1,0,6,0,9,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x193149325a0e4c931478e41862082902),(1,p 0x64c524992838f1cc5162906)] ?_
  decide +kernel

theorem step99171 : Forces 13 101 10 [4,7,8,0,1,0,6,0,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x32990838f1cc5162906),(1666,p 0x9a2420e3463142908),(1667,p 0x4210)] ?_
  decide +kernel

theorem step48589 : Forces 13 101 9 [4,7,8,0,1,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step99166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99167⟩, True.intro⟩, step99168⟩, True.intro⟩, step99169⟩, step99170⟩, step99171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48590 : Forces 13 101 9 [4,7,0,8,1,0,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(811,p 0x32cb2520e448314418834518828c2),(270,p 0x32ca6420e44731439882c518818c2)] ?_
  decide +kernel

theorem step48591 : Forces 13 101 9 [4,7,0,0,1,8,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(64,p 0x32cb2620e31061882933c718838c2),(278,p 0x32cb2620e25061282913c718830c2),(363,p 0xcb2990838f2c318818c2),(1111,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step99172 : Forces 13 101 10 [4,7,0,0,1,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step165239 : Forces 13 101 11 [4,7,9,0,1,0,6,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step165240 : Forces 13 101 11 [4,7,9,10,1,0,6,8,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step165241 : Forces 13 101 11 [4,7,9,0,1,10,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step165242 : Forces 13 101 11 [4,7,9,0,1,0,6,8,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931478c41852082902),(454,p 0xc98a48c520528e4c931478c41852082902)] ?_
  decide +kernel

theorem step165243 : Forces 13 101 11 [4,7,9,0,1,0,6,8,0,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e44831478a41852082902),(834,p 0x264a503c73142908)] ?_
  decide +kernel

theorem step99173 : Forces 13 101 10 [4,7,9,0,1,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step165239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165240⟩, True.intro⟩, step165241⟩, True.intro⟩, True.intro⟩, step165242⟩, step165243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99174 : Forces 13 101 10 [4,7,0,9,1,0,6,8,0,0,3,2] [] Required := by
  refine priced 28 [(1,p 0x1964c4a04a4e4c8314418834518828c2),(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x1964b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step99175 : Forces 13 101 10 [4,7,0,0,1,9,6,8,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0524e25261292913c618830c2),(2,p 0x32992940b1c318818c2),(3,p 0x6494a458e18c4),(6,p 0x4a52)] ?_
  decide +kernel

theorem step99176 : Forces 13 101 10 [4,7,0,0,1,0,6,8,9,0,3,2] [] Required := by
  refine priced 9997 [(500,p 0x19314918a40c51c99262913c618828c2),(333,p 0x19314918a40c51c992628d2c518828c2)] ?_
  decide +kernel

theorem step99177 : Forces 13 101 10 [4,7,0,0,1,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step48592 : Forces 13 101 9 [4,7,0,0,1,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step99172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99173⟩, step99174⟩, True.intro⟩, step99175⟩, True.intro⟩, True.intro⟩, step99176⟩, step99177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48593 : Forces 13 101 9 [4,7,0,0,1,0,6,0,8,0,3,2] [] Required := by
  refine priced 10002 [(614,p 0x32629264c41c992628f3c618828c2),(88,p 0x3262924c941c78e628d2c518818c2),(175,p 0x3262924c841c78e628d2c318818c2),(88,p 0x3262924c841c78e628b2c318818c2),(88,p 0x3262924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48594 : Forces 13 101 9 [4,7,0,0,1,0,6,0,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step21280 : Forces 13 101 8 [4,7,0,0,1,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48589⟩, step48590⟩, True.intro⟩, step48591⟩, True.intro⟩, step48592⟩, step48593⟩, step48594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48595 : Forces 13 101 9 [4,0,7,0,1,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step99178 : Forces 13 101 10 [4,8,7,0,1,0,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step99179 : Forces 13 101 10 [4,8,7,9,1,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step99180 : Forces 13 101 10 [4,8,7,0,1,9,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step99181 : Forces 13 101 10 [4,8,7,0,1,0,6,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step99182 : Forces 13 101 10 [4,8,7,0,1,0,6,0,9,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x193149325a0e4c931478e41862082902),(953,p 0x64b524992838f1cc5162906)] ?_
  decide +kernel

theorem step99183 : Forces 13 101 10 [4,8,7,0,1,0,6,0,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step48596 : Forces 13 101 9 [4,8,7,0,1,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step99178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99179⟩, True.intro⟩, step99180⟩, True.intro⟩, step99181⟩, step99182⟩, step99183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48597 : Forces 13 101 9 [4,0,7,8,1,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48598 : Forces 13 101 9 [4,0,7,0,1,8,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step48599 : Forces 13 101 9 [4,0,7,0,1,0,6,8,0,0,3,2] [] Required := by
  refine priced 5002 [(349,p 0x32c98940c49c99262911c83162882),(116,p 0x6494a478e628b14830e1882),(465,p 0xa5281084)] ?_
  decide +kernel

theorem step48600 : Forces 13 101 9 [4,0,7,0,1,0,6,0,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32629264a41c992628f1c83162882),(2,p 0x325a924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step48601 : Forces 13 101 9 [4,0,7,0,1,0,6,0,0,8,3,2] [] Required := by
  refine priced 10000 [(588,p 0x1964b41c890628f1883162882),(588,p 0x194c841c78e628b14830e1882),(589,p 0x4d121071e398a14840e1882),(588,p 0x84201084)] ?_
  decide +kernel

theorem step21281 : Forces 13 101 8 [4,0,7,0,1,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48596⟩, True.intro⟩, step48597⟩, True.intro⟩, step48598⟩, True.intro⟩, step48599⟩, step48600⟩, step48601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21282 : Forces 13 101 8 [4,0,0,7,1,0,6,0,0,0,3,2] [] Required := by
  refine priced 9997 [(196,p 0x65964c41c990628831079a2882),(588,p 0x65964a41c89062883106962882),(196,p 0x6594c841c88e62873106962082),(589,p 0xa5281084)] ?_
  decide +kernel

theorem step21283 : Forces 13 101 8 [4,0,0,0,1,7,6,0,0,0,3,2] [] Required := by
  refine priced 10007 [(330,p 0x65964c41c620c31052679e3882),(28,p 0x6594c941c4a0c25051e79e3882),(152,p 0x1965321071e38e1882),(587,p 0x194d321071638e1882),(153,p 0x194d121071638e1082),(764,p 0x1525291638e1082)] ?_
  decide +kernel

theorem step21284 : Forces 13 101 8 [4,0,0,0,1,0,6,7,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x659312818939324c5227962882),(333,p 0x32992940f1cc51638e1882),(333,p 0x314a1638a1082),(1334,p 0xe1084)] ?_
  decide +kernel

theorem step21285 : Forces 13 101 8 [4,0,0,0,1,0,6,0,7,0,3,2] [] Required := by
  refine priced 9998 [(114,p 0x64c524c98839324c51e79e3882),(341,p 0x64c524c98839324c51e79a2882),(113,p 0x64c524c94839324c51e79a2882),(568,p 0x64c524992838f1cc51658e1882)] ?_
  decide +kernel

theorem step21286 : Forces 13 101 8 [4,0,0,0,1,0,6,0,0,7,3,2] [] Required := by
  refine priced 9998 [(385,p 0x32c98839120c51e6962882),(384,p 0x32c94839120c51e6962882),(769,p 0x2a890838f1cc51638e1882)] ?_
  decide +kernel

theorem step9847 : Forces 13 101 7 [4,0,0,0,1,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21280⟩, step21281⟩, step21282⟩, True.intro⟩, step21283⟩, True.intro⟩, step21284⟩, step21285⟩, step21286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21287 : Forces 13 101 8 [4,0,0,0,1,0,0,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step48602 : Forces 13 101 9 [4,7,0,0,1,0,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step99184 : Forces 13 101 10 [4,7,8,0,1,0,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step99185 : Forces 13 101 10 [4,7,8,9,1,0,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step99186 : Forces 13 101 10 [4,7,8,0,1,9,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(57,p 0x1964c4a0a92730939488e41862083102),(312,p 0x1964c4a0a92730939468c41852082902),(455,p 0x1964c4a0990730839468c41852082902),(738,p 0x194c94a088e73073942908)] ?_
  decide +kernel

theorem step99187 : Forces 13 101 10 [4,7,8,0,1,0,9,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step99188 : Forces 13 101 10 [4,7,8,0,1,0,0,6,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step99189 : Forces 13 101 10 [4,7,8,0,1,0,0,6,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98941344831468a41852082102),(1,p 0x1294913c63142908)] ?_
  decide +kernel

theorem step48603 : Forces 13 101 9 [4,7,8,0,1,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step99184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99185⟩, True.intro⟩, step99186⟩, step99187⟩, True.intro⟩, step99188⟩, step99189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48604 : Forces 13 101 9 [4,7,0,8,1,0,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x32c9894134c831439882c518828c2),(286,p 0x32c92941144831439882c518820c2)] ?_
  decide +kernel

theorem step48605 : Forces 13 101 9 [4,7,0,0,1,8,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98941524e612729134618828c2),(222,p 0x32c96941320e610728d2c318818c2),(111,p 0x3299294111ce60e728b1c318818c2),(1222,p 0xa52818c6)] ?_
  decide +kernel

theorem step48606 : Forces 13 101 9 [4,7,0,0,1,0,8,6,0,0,3,2] [] Required := by
  refine priced 9998 [(263,p 0x32c98940c49c992629134518828c2),(526,p 0x32c98940a49c890628f34518828c2),(527,p 0x194c94a078e628b1c318818c2)] ?_
  decide +kernel

theorem step48607 : Forces 13 101 9 [4,7,0,0,1,0,0,6,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a992628d2c518828c2)] ?_
  decide +kernel

theorem step48608 : Forces 13 101 9 [4,7,0,0,1,0,0,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step21288 : Forces 13 101 8 [4,7,0,0,1,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step48602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48603⟩, step48604⟩, True.intro⟩, step48605⟩, step48606⟩, True.intro⟩, step48607⟩, step48608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21289 : Forces 13 101 8 [4,0,7,0,1,0,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(286,p 0x65931282e992628f1883162882),(571,p 0x659312826890628d1883162882),(572,p 0x194c94a089e398a14840e1882),(285,p 0x739c1084)] ?_
  decide +kernel

theorem step21290 : Forces 13 101 8 [4,0,0,7,1,0,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x65931282699062883106962882),(541,p 0x65931282699062873105962882),(270,p 0x65929282689062873105962882)] ?_
  decide +kernel

theorem step21291 : Forces 13 101 8 [4,0,0,0,1,7,0,6,0,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x65931282a49cc24e52269a2882),(323,p 0x65929282641cc20e51a58e1882),(645,p 0xb52838a1082),(645,p 0xe1084)] ?_
  decide +kernel

theorem step21292 : Forces 13 101 8 [4,0,0,0,1,0,7,6,0,0,3,2] [] Required := by
  refine priced 10004 [(333,p 0x659312818939324c52279a2882),(334,p 0x659312818939324c5226962882),(666,p 0xc92948d18c51638e1082),(1334,p 0xe1084)] ?_
  decide +kernel

theorem step21293 : Forces 13 101 8 [4,0,0,0,1,0,0,6,7,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0x64c524629065324c51e69a3082),(123,p 0x64c52462904d324c51e69a3082),(247,p 0x64c52462904d324c51e6962882),(618,p 0x3262924cf1cc51658e1882)] ?_
  decide +kernel

theorem step21294 : Forces 13 101 8 [4,0,0,0,1,0,0,6,0,7,3,2] [] Required := by
  refine priced 10003 [(455,p 0x32625055120c51e6962882),(454,p 0x3262504d120c51a58e1882),(455,p 0x4a5244d18c51638e1882),(909,p 0x4a5244d18c51638e1082)] ?_
  decide +kernel

theorem step9848 : Forces 13 101 7 [4,0,0,0,1,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step21287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21288⟩, step21289⟩, step21290⟩, True.intro⟩, step21291⟩, step21292⟩, True.intro⟩, step21293⟩, step21294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9849 : Forces 13 101 7 [4,0,0,0,1,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e69a3082),(123,p 0xc98a4994d324c51e69a3082),(247,p 0xc98a4994d324c51e6962882),(618,p 0xc98a4934cf1cc51658e1882)] ?_
  decide +kernel

theorem step9850 : Forces 13 101 7 [4,0,0,0,1,0,0,0,0,6,3,2] [] Required := by
  refine priced 10003 [(805,p 0x65955120c51e6962882),(115,p 0x65344f1cc51638e1882),(114,p 0x55144f1cc51638e1882),(230,p 0x55144f1cc51638e1082),(115,p 0x4d144d18c51638e1082),(115,p 0x1345134631438a1082),(230,p 0x1344f34631438a1082),(230,p 0x1344739c38a1082)] ?_
  decide +kernel

theorem step1314 : Forces 13 101 5 [0,4,0,0,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(294,p 0x1965955324c51e68a310b),(294,p 0x196574d120c51e58a310b),(294,p 0x196574d120c51a58a310b),(589,p 0x1955344f1cc5163863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step1315 : Forces 13 101 5 [0,0,4,0,1,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(88,p 0x196595d324c51e390634d),(175,p 0x196595d324c51a31062cb),(88,p 0x1965955324c51a31062cb),(175,p 0x1965955320c51a31062cb),(88,p 0x196554d120c51a31062cb),(877,p 0x1955344f1cc51629061c7),(351,p 0xaa689e318c1c7),(790,p 0x3)] ?_
  decide +kernel

theorem step1316 : Forces 13 101 5 [0,0,0,4,1,0,0,0,0,0,3,2] [] Required := by
  refine collision 3 5 10 12 5 ?_
  decide +kernel

theorem step1317 : Forces 13 101 5 [0,0,0,0,1,4,0,0,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 5 ?_
  decide +kernel

theorem step1318 : Forces 13 101 5 [0,0,0,0,1,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x19659310726498a3cf2cb),(357,p 0x19655290722418a3cb2cb),(357,p 0x1955325071e398a2cb1c7),(358,p 0x1955121071e398a2c71c7),(1428,p 0x143)] ?_
  decide +kernel

theorem step1319 : Forces 13 101 5 [0,0,0,0,1,0,0,4,0,0,3,2] [] Required := by
  refine priced 9999 [(127,p 0x1964c4a0ca6498a44d34b),(126,p 0x1964c4a0ca6498a44d2cb),(127,p 0x1964c4a0aa6498a44d2cb),(379,p 0x1964c4a09a2418a34d2cb),(760,p 0x194c94a089e318a2c71c7),(190,p 0x143)] ?_
  decide +kernel

theorem step1320 : Forces 13 101 5 [0,0,0,0,1,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(247,p 0x19314932ca6498a3cd34d),(123,p 0x193149329a6498a3cd34d),(247,p 0x193149329a6498a3cd2cb),(618,p 0x1931492699e398a2cb1c7),(4197,p 0x3)] ?_
  decide +kernel

theorem step1321 : Forces 13 101 5 [0,0,0,0,1,0,0,0,0,4,3,2] [] Required := by
  refine priced 10002 [(75,p 0xcb2aa6418a3cd2cb),(298,p 0xcb2aa6418a3cb2cb),(75,p 0xcb29a6418a3cb2cb),(74,p 0xcb29a2418a3cb2cb),(299,p 0xcb29a2418a34b2cb),(75,p 0xcaa8a2418a34b2c7),(149,p 0xaa689e398a3471c7),(373,p 0xaa289e398a2c71c7),(149,p 0x9a279e318a2c71c7),(75,p 0x39ce145),(149,p 0x143),(3209,p 0x3)] ?_
  decide +kernel

theorem step68 : Forces 13 101 3 [0,0,0,0,0,1,0,0,0,0,0,0] [2] Required := by
  refine priced 18 [(1,p 0x32cb2cb299273113cb2cb),(1,p 0x32cb2ca6990730f349249),(1,p 0x32cb29a688e730d2c71c7),(6,p 0x18c603)] ?_
  decide +kernel

theorem step335 : Forces 13 101 4 [2,0,0,0,0,1,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594c939889e5962882),(1,p 0x196596534c839879a4922082),(1,p 0x196594d344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
