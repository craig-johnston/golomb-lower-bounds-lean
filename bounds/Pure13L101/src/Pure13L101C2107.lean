import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1252 : Forces 13 101 5 [2,0,0,0,1,0,0,0,0,0,3,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594d320c51e5962882),(1,p 0xc98c5996534d11cc51a4922082),(1,p 0xc98c5994d344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1253 : Forces 13 101 5 [2,4,0,0,1,0,0,0,0,0,3,0] [] Required := by
  refine priced 10000 [(294,p 0x64c62ccb2caa992628f34518828c2),(294,p 0x64c62ccb2ba6890628f2c518828c2),(294,p 0x64c62ccb2ba6890628d2c518828c2),(589,p 0x64c62ccaa9a278e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step1254 : Forces 13 101 5 [2,0,4,0,1,0,0,0,0,0,3,0] [] Required := by
  refine priced 10001 [(82,p 0x64c62ccb2cae992628f1c831a3082),(656,p 0x64c62ccb2baa990628d1883162882),(246,p 0x64c62ccae9a278e628b14830e1882),(327,p 0x64c62ccaa9a278e628b14830e1882),(328,p 0xc98c5974d144d18c50e1882),(82,p 0x64c62c4a521ce70e1882)] ?_
  decide +kernel

theorem step1255 : Forces 13 101 5 [2,0,0,4,1,0,0,0,0,0,3,0] [] Required := by
  refine priced 10000 [(270,p 0x64c62ccb2cae990628831079a3082),(361,p 0x64c62ccb2ca699062873105962882),(270,p 0x64c62ccb2ca689062873105962882),(90,p 0x64c62ccb29a688e62873105962882),(180,p 0x64c62cc92948f18c60a1082),(30,p 0x64c62c62941ce70a1082),(180,p 0x64c62c52941ce70a1082)] ?_
  decide +kernel

theorem step1256 : Forces 13 101 5 [2,0,0,0,1,4,0,0,0,0,3,0] [] Required := by
  refine priced 10002 [(586,p 0x64c62ccb2ca649cc24e51e69a3082),(34,p 0x64c62ccb2ba241cc20e51a48e1882),(368,p 0x64c62ccae9a241cc20e51a38e1882),(226,p 0x64c62ccae9a239cc1ce51638e1882),(118,p 0x64c62ccae99e39cc1ce51638e1882),(226,p 0x3263166534cf1ce61638e1882),(17,p 0x3263165d344739c38a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1257 : Forces 13 101 5 [2,0,0,0,1,0,4,0,0,0,3,0] [] Required := by
  refine priced 9998 [(256,p 0x64c62ccb2c96839324c51e6962882),(257,p 0x64c62ccb2b94839120c51e5962882),(256,p 0x64c62ccb2a92839120c51e5962882),(257,p 0x64c62ccaa992838f1cc51658e1882),(512,p 0x64c62ccaa990838f1cc51638e1882),(770,p 0xc6301084),(513,p 0x6318)] ?_
  decide +kernel

theorem step1258 : Forces 13 101 5 [2,0,0,0,1,0,0,4,0,0,3,0] [] Required := by
  refine priced 10000 [(213,p 0x64c62ccb262505d324c52269a3082),(213,p 0x64c62ccb262505d324c5226962882),(212,p 0x64c62ccb2625055320c51e6962882),(213,p 0x64c62cca64a5044f18c51638e1882),(851,p 0x64c62cca64a5044d18c51638e1882),(107,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1259 : Forces 13 101 5 [2,0,0,0,1,0,0,0,4,0,3,0] [] Required := by
  refine priced 9998 [(588,p 0x64c62cc98a4995d324c51e69a3082),(588,p 0x64c62cc98a4934cf1cc51658e1882),(883,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1260 : Forces 13 101 5 [2,0,0,0,1,0,0,0,0,4,3,0] [] Required := by
  refine priced 9998 [(563,p 0x64c62c631465955120c51e6962882),(188,p 0x64c62c631465955120c51e5962882),(47,p 0x64c62c63145d344f1cc51a38e1882),(610,p 0x64c62c631455344f1cc51638e1882),(47,p 0x64c62c631455144f1cc51638e1882),(141,p 0x64c62c631455144d18c51638e1882),(47,p 0x64c62c63145513cd18c51638e1882),(94,p 0x326316318a2279a318a10840a1082),(117,p 0x318c0a1082)] ?_
  decide +kernel

theorem step3747 : Forces 13 101 6 [2,0,0,0,1,0,0,0,0,0,3,4] [5] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step3748 : Forces 13 101 6 [2,5,0,0,1,0,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step9622 : Forces 13 101 7 [2,0,5,0,1,0,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step9623 : Forces 13 101 7 [2,6,5,0,1,0,0,0,0,0,3,4] [] Required := by
  refine priced 10001 [(968,p 0x65955344831468a41852082902),(322,p 0x195d344f1cc5162906),(323,p 0x329a689a318a),(645,p 0x2a9a279a318a),(645,p 0x9a239ce)] ?_
  decide +kernel

theorem step9624 : Forces 13 101 7 [2,0,5,6,1,0,0,0,0,0,3,4] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9625 : Forces 13 101 7 [2,0,5,0,1,6,0,0,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9626 : Forces 13 101 7 [2,0,5,0,1,0,6,0,0,0,3,4] [] Required := by
  refine priced 9999 [(526,p 0x65964b41c992628f1883162882),(1053,p 0x6554c841c78e628b14830e1882),(1579,p 0x1084)] ?_
  decide +kernel

theorem step9627 : Forces 13 101 7 [2,0,5,0,1,0,0,6,0,0,3,4] [] Required := by
  refine priced 10004 [(267,p 0x65931282e992628f1883162882),(600,p 0x659312826890628d1883162882),(533,p 0x194c94a089e398a14840e1882),(67,p 0x2a4a5244d18c50e1882),(333,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step9628 : Forces 13 101 7 [2,0,5,0,1,0,0,0,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x64c524cb2992628f18831a3082),(123,p 0x64c524ca6992628f18831a3082),(247,p 0x64c524ca6992628f1883162882),(618,p 0x64c5249a678e628b14830e1882)] ?_
  decide +kernel

theorem step9629 : Forces 13 101 7 [2,0,5,0,1,0,0,0,0,6,3,4] [] Required := by
  refine priced 10001 [(278,p 0x32caa890628f1883162882),(1111,p 0x329a278e628b14830e1882),(833,p 0x2a8a278c628b10830e1882),(556,p 0x89e318c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step3749 : Forces 13 101 6 [2,0,5,0,1,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step9622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9623⟩, True.intro⟩, step9624⟩, True.intro⟩, step9625⟩, step9626⟩, step9627⟩, step9628⟩, step9629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3750 : Forces 13 101 6 [2,0,0,5,1,0,0,0,0,0,3,4] [] Required := by
  refine priced 9998 [(441,p 0xcb2caa89062883106962882),(294,p 0xcb2ca689062873106962882),(294,p 0xcb2aa689062873105962882),(442,p 0x5d344f18c60a1082),(147,p 0x12948f18c60a1082),(294,p 0x4a521ce70a1082)] ?_
  decide +kernel

theorem step3751 : Forces 13 101 6 [2,0,0,0,1,5,0,0,0,0,3,4] [] Required := by
  refine priced 10000 [(230,p 0xcb2caa49cc24e52269a3082),(251,p 0xcb2ca649cc24e51e69a3082),(42,p 0xcb2aa641cc20e51a58e1882),(105,p 0xcb2aa241cc20e51a58e1882),(41,p 0xcb29a241cc20e51a58e1882),(607,p 0xcae9a239cc1ce51a38e1882),(377,p 0x6534d11ce61638e1882),(167,p 0x4c842038e1082)] ?_
  decide +kernel

theorem step9630 : Forces 13 101 7 [2,0,0,0,1,0,5,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step98604 : Forces 13 101 10 [2,6,0,0,1,0,5,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step164598 : Forces 13 101 11 [2,6,9,0,1,0,5,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step164599 : Forces 13 101 11 [2,6,9,10,1,0,5,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step164600 : Forces 13 101 11 [2,6,9,0,1,10,5,0,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step164601 : Forces 13 101 11 [2,6,9,0,1,0,5,10,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step251795 : Forces 13 101 12 [2,6,9,0,1,0,5,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251796 : Forces 13 101 12 [2,6,9,11,1,0,5,0,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step251797 : Forces 13 101 12 [2,6,9,0,1,11,5,0,10,0,3,4] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step251798 : Forces 13 101 12 [2,6,9,0,1,0,5,11,10,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step251799 : Forces 13 101 12 [2,6,9,0,1,0,5,0,10,11,3,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step164602 : Forces 13 101 11 [2,6,9,0,1,0,5,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step251795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251796⟩, True.intro⟩, step251797⟩, True.intro⟩, step251798⟩, True.intro⟩, step251799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164603 : Forces 13 101 11 [2,6,9,0,1,0,5,0,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98605 : Forces 13 101 10 [2,6,9,0,1,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step164598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164599⟩, True.intro⟩, step164600⟩, True.intro⟩, step164601⟩, step164602⟩, step164603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98606 : Forces 13 101 10 [2,6,0,9,1,0,5,0,0,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0x32cb2520e4c8314418834518828c2),(714,p 0x32caa4a0e44731439882c518828c2),(1072,p 0x154c8420318c),(357,p 0xa5284210)] ?_
  decide +kernel

theorem step98607 : Forces 13 101 10 [2,6,0,0,1,9,5,0,0,0,3,4] [] Required := by
  refine priced 10000 [(323,p 0x32cb2520e250612828f34618828c2),(322,p 0x32cb24a0e250610828f34618828c2),(323,p 0xcaa990838d1c318818c2),(645,p 0xcaa990838b1c318818c2)] ?_
  decide +kernel

theorem step164604 : Forces 13 101 11 [2,6,0,0,1,0,5,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251800 : Forces 13 101 12 [2,6,10,0,1,0,5,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251801 : Forces 13 101 12 [2,6,10,11,1,0,5,9,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step251802 : Forces 13 101 12 [2,6,10,0,1,11,5,9,0,0,3,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step251803 : Forces 13 101 12 [2,6,10,0,1,0,5,9,11,0,3,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e4c931488e41862083102),(500,p 0xc98a48c520628e4c931478a41852082902)] ?_
  decide +kernel

theorem step251804 : Forces 13 101 12 [2,6,10,0,1,0,5,9,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164605 : Forces 13 101 11 [2,6,10,0,1,0,5,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step251800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251801⟩, True.intro⟩, step251802⟩, True.intro⟩, True.intro⟩, step251803⟩, step251804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164606 : Forces 13 101 11 [2,6,0,10,1,0,5,9,0,0,3,4] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step164607 : Forces 13 101 11 [2,6,0,0,1,10,5,9,0,0,3,4] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164608 : Forces 13 101 11 [2,6,0,0,1,0,5,9,10,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164609 : Forces 13 101 11 [2,6,0,0,1,0,5,9,0,10,3,4] [] Required := by
  refine priced 10000 [(833,p 0xc98940b49c890628f2c518828c2),(834,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step98608 : Forces 13 101 10 [2,6,0,0,1,0,5,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step164604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164605⟩, step164606⟩, True.intro⟩, step164607⟩, True.intro⟩, True.intro⟩, step164608⟩, step164609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164610 : Forces 13 101 11 [2,6,0,0,1,0,5,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251805 : Forces 13 101 12 [2,6,10,0,1,0,5,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251806 : Forces 13 101 12 [2,6,10,11,1,0,5,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step251807 : Forces 13 101 12 [2,6,10,0,1,11,5,0,9,0,3,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step251808 : Forces 13 101 12 [2,6,10,0,1,0,5,11,9,0,3,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step251809 : Forces 13 101 12 [2,6,10,0,1,0,5,0,9,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164611 : Forces 13 101 11 [2,6,10,0,1,0,5,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step251805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251806⟩, True.intro⟩, step251807⟩, True.intro⟩, step251808⟩, True.intro⟩, step251809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164612 : Forces 13 101 11 [2,6,0,10,1,0,5,0,9,0,3,4] [] Required := by
  refine priced 10000 [(741,p 0x1931492e520e4c831439882c518828c2),(370,p 0x1931492a4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step164613 : Forces 13 101 11 [2,6,0,0,1,10,5,0,9,0,3,4] [] Required := by
  refine priced 10006 [(61,p 0x19314932620e31061882933c718838c2),(346,p 0x19314932620e25061282913c718838c2),(426,p 0x64b524990838d1c318818c2),(447,p 0xc528990838b1c318818c2),(427,p 0xc528890838b1c318818c2)] ?_
  decide +kernel

theorem step164614 : Forces 13 101 11 [2,6,0,0,1,0,5,10,9,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164615 : Forces 13 101 11 [2,6,0,0,1,0,5,0,9,10,3,4] [] Required := by
  refine priced 10004 [(619,p 0x64a41c890628f2c518828c2),(206,p 0x54941c78e628d2c518820c2),(309,p 0x4c841c78e628d1c318818c2),(619,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98609 : Forces 13 101 10 [2,6,0,0,1,0,5,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step164610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164611⟩, step164612⟩, True.intro⟩, step164613⟩, True.intro⟩, step164614⟩, True.intro⟩, step164615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98610 : Forces 13 101 10 [2,6,0,0,1,0,5,0,0,9,3,4] [] Required := by
  refine priced 10000 [(278,p 0x1964b41c890628f2c518828c2),(555,p 0x195c941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48240 : Forces 13 101 9 [2,6,0,0,1,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step98604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98605⟩, step98606⟩, True.intro⟩, step98607⟩, True.intro⟩, step98608⟩, step98609⟩, step98610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21090 : Forces 13 101 8 [2,6,0,0,1,0,5,0,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step48240
  decide +kernel

theorem step9631 : Forces 13 101 7 [2,6,0,0,1,0,5,0,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step21090
  decide +kernel

theorem step9632 : Forces 13 101 7 [2,0,6,0,1,0,5,0,0,0,3,4] [] Required := by
  refine priced 9999 [(526,p 0x65964b41c992628f1883162882),(1053,p 0x6554c841c78e628b14830e1882),(1579,p 0x1084)] ?_
  decide +kernel

theorem step9633 : Forces 13 101 7 [2,0,0,6,1,0,5,0,0,0,3,4] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9634 : Forces 13 101 7 [2,0,0,0,1,6,5,0,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9635 : Forces 13 101 7 [2,0,0,0,1,0,5,6,0,0,3,4] [] Required := by
  refine priced 10002 [(42,p 0x659312818939324c52289e3082),(208,p 0x659312818939324c51e6962882),(500,p 0x659312816939120c51e5962882),(500,p 0x32992941120c51658e1882),(1875,p 0x1084)] ?_
  decide +kernel

theorem step9636 : Forces 13 101 7 [2,0,0,0,1,0,5,0,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x64c524c98839324c51e69a3082),(123,p 0x64c524c92839324c51e69a3082),(247,p 0x64c524c92839324c51e6962882),(618,p 0x64c524992838f1cc51658e1882)] ?_
  decide +kernel

theorem step9637 : Forces 13 101 7 [2,0,0,0,1,0,5,0,0,6,3,4] [] Required := by
  refine priced 10001 [(111,p 0x32c98839324c5226962882),(667,p 0x32b94839120c51e6962882),(222,p 0x32990838f1cc51638e1882),(444,p 0x2a990838f1cc51638e1882),(223,p 0x842038a1082),(111,p 0x21080a1082),(222,p 0xa1082)] ?_
  decide +kernel

theorem step3752 : Forces 13 101 6 [2,0,0,0,1,0,5,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step9630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9631⟩, step9632⟩, step9633⟩, True.intro⟩, step9634⟩, True.intro⟩, step9635⟩, step9636⟩, step9637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9638 : Forces 13 101 7 [2,0,0,0,1,0,0,5,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step98611 : Forces 13 101 10 [2,6,0,0,1,0,0,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164616 : Forces 13 101 11 [2,6,9,0,1,0,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164617 : Forces 13 101 11 [2,6,9,10,1,0,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step164618 : Forces 13 101 11 [2,6,9,0,1,10,0,5,0,0,3,4] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730939478c41852082902),(666,p 0xca64a504473982908),(667,p 0x32992940839c2908)] ?_
  decide +kernel

theorem step164619 : Forces 13 101 11 [2,6,9,0,1,0,10,5,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step164620 : Forces 13 101 11 [2,6,9,0,1,0,0,5,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step164621 : Forces 13 101 11 [2,6,9,0,1,0,0,5,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98612 : Forces 13 101 10 [2,6,9,0,1,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step164616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164617⟩, True.intro⟩, step164618⟩, step164619⟩, True.intro⟩, step164620⟩, step164621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98613 : Forces 13 101 10 [2,6,0,9,1,0,0,5,0,0,3,4] [] Required := by
  refine priced 10002 [(175,p 0x32c9894134c8314418834618830c2),(702,p 0x32c9894134c831439882c518828c2),(176,p 0x32c96941144831439882c518828c2)] ?_
  decide +kernel

theorem step98614 : Forces 13 101 10 [2,6,0,0,1,9,0,5,0,0,3,4] [] Required := by
  refine priced 10001 [(385,p 0x32c98941724e612729134618830c2),(384,p 0x32c98941524e612728f34518828c2),(193,p 0x3299294111ce60e728b1c318818c2),(961,p 0xa52818c6),(385,p 0x5294)] ?_
  decide +kernel

theorem step164622 : Forces 13 101 11 [2,6,0,0,1,0,9,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step251810 : Forces 13 101 12 [2,6,10,0,1,0,9,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251811 : Forces 13 101 12 [2,6,10,11,1,0,9,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step251812 : Forces 13 101 12 [2,6,10,0,1,11,9,5,0,0,3,4] [] Required := by
  refine priced 9996 [(120,p 0xcb26250312714930949488c41862082902),(362,p 0xcb26250292712930949488c41862082902),(120,p 0xcb26250292712930949488a41852082902),(1205,p 0x194c94a02908)] ?_
  decide +kernel

theorem step251813 : Forces 13 101 12 [2,6,10,0,1,0,9,5,11,0,3,4] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step251814 : Forces 13 101 12 [2,6,10,0,1,0,9,5,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164623 : Forces 13 101 11 [2,6,10,0,1,0,9,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step251810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251811⟩, True.intro⟩, step251812⟩, True.intro⟩, True.intro⟩, step251813⟩, step251814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164624 : Forces 13 101 11 [2,6,0,10,1,0,9,5,0,0,3,4] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step164625 : Forces 13 101 11 [2,6,0,0,1,10,9,5,0,0,3,4] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164626 : Forces 13 101 11 [2,6,0,0,1,0,9,5,10,0,3,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992628f34618828c2)] ?_
  decide +kernel

theorem step164627 : Forces 13 101 11 [2,6,0,0,1,0,9,5,0,10,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c992629134518828c2),(2,p 0x94a468c628b1c318818c2)] ?_
  decide +kernel

theorem step98615 : Forces 13 101 10 [2,6,0,0,1,0,9,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step164622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164623⟩, step164624⟩, True.intro⟩, step164625⟩, True.intro⟩, True.intro⟩, step164626⟩, step164627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98616 : Forces 13 101 10 [2,6,0,0,1,0,0,5,9,0,3,4] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step164628 : Forces 13 101 11 [2,6,0,0,1,0,0,5,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164629 : Forces 13 101 11 [2,6,10,0,1,0,0,5,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step164630 : Forces 13 101 11 [2,6,0,10,1,0,0,5,0,9,3,4] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step403298 : Forces 13 101 14 [2,6,0,0,1,10,0,5,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step403299 : Forces 13 101 14 [2,6,13,0,1,10,0,5,0,9,3,4] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step403300 : Forces 13 101 14 [2,6,0,13,1,10,0,5,0,9,3,4] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839439c834518828c2),(1667,p 0x12948839c18c6)] ?_
  decide +kernel

theorem step431791 : Forces 13 101 15 [2,6,0,0,1,10,13,5,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step444392 : Forces 13 101 16 [2,6,14,0,1,10,13,5,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step444393 : Forces 13 101 16 [2,6,14,15,1,10,13,5,0,9,3,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step444394 : Forces 13 101 16 [2,6,14,0,1,10,13,5,15,9,3,4] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step431792 : Forces 13 101 15 [2,6,14,0,1,10,13,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step444392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431793 : Forces 13 101 15 [2,6,0,14,1,10,13,5,0,9,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step431794 : Forces 13 101 15 [2,6,0,0,1,10,13,5,14,9,3,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step403301 : Forces 13 101 14 [2,6,0,0,1,10,13,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step431791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431792⟩, step431793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403302 : Forces 13 101 14 [2,6,0,0,1,10,0,5,13,9,3,4] [] Required := by
  refine priced 10002 [(75,p 0x1524e610728f34518828c2),(298,p 0x1524e610728f2c518828c2),(75,p 0x1324e610728f2c518828c2),(74,p 0x1320e610728f2c518828c2),(299,p 0x1320e610728d2c518828c2),(75,p 0x1120e610728d2c518818c2),(149,p 0x111ce60e728d1c318818c2),(373,p 0x111ce60e728b1c318818c2),(149,p 0x78e730b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step348134 : Forces 13 101 13 [2,6,0,0,1,10,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step403298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403299⟩, step403300⟩, True.intro⟩, True.intro⟩, step403301⟩, True.intro⟩, step403302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251815 : Forces 13 101 12 [2,6,0,0,1,10,0,5,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step348134
  decide +kernel

theorem step164631 : Forces 13 101 11 [2,6,0,0,1,10,0,5,0,9,3,4] [] Required := by
  refine advance 4 6 ?_ step251815
  decide +kernel

theorem step164632 : Forces 13 101 11 [2,6,0,0,1,0,10,5,0,9,3,4] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c992629134518828c2),(2,p 0x94a468c628b1c318818c2)] ?_
  decide +kernel

theorem step164633 : Forces 13 101 11 [2,6,0,0,1,0,0,5,10,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step98617 : Forces 13 101 10 [2,6,0,0,1,0,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step164628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164629⟩, step164630⟩, True.intro⟩, step164631⟩, step164632⟩, True.intro⟩, step164633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48241 : Forces 13 101 9 [2,6,0,0,1,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step98611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98612⟩, step98613⟩, True.intro⟩, step98614⟩, step98615⟩, True.intro⟩, step98616⟩, step98617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21091 : Forces 13 101 8 [2,6,0,0,1,0,0,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step48241
  decide +kernel

theorem step9639 : Forces 13 101 7 [2,6,0,0,1,0,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step21091
  decide +kernel

theorem step9640 : Forces 13 101 7 [2,0,6,0,1,0,0,5,0,0,3,4] [] Required := by
  refine priced 10004 [(267,p 0x65931282e992628f1883162882),(600,p 0x659312826890628d1883162882),(533,p 0x194c94a089e398a14840e1882),(67,p 0x2a4a5244d18c50e1882),(333,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step9641 : Forces 13 101 7 [2,0,0,6,1,0,0,5,0,0,3,4] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9642 : Forces 13 101 7 [2,0,0,0,1,6,0,5,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9643 : Forces 13 101 7 [2,0,0,0,1,0,6,5,0,0,3,4] [] Required := by
  refine priced 10002 [(42,p 0x659312818939324c52289e3082),(208,p 0x659312818939324c51e6962882),(500,p 0x659312816939120c51e5962882),(500,p 0x32992941120c51658e1882),(1875,p 0x1084)] ?_
  decide +kernel

theorem step9644 : Forces 13 101 7 [2,0,0,0,1,0,0,5,6,0,3,4] [] Required := by
  refine priced 10002 [(247,p 0x64c524629065324c51e69a3082),(123,p 0x64c52462904d324c51e69a3082),(247,p 0x64c52462904d324c51e6962882),(618,p 0x3262924cf1cc51658e1882)] ?_
  decide +kernel

theorem step9645 : Forces 13 101 7 [2,0,0,0,1,0,0,5,0,6,3,4] [] Required := by
  refine priced 10002 [(313,p 0x3262505d120c51e6962882),(156,p 0x32625055120c51a6962882),(312,p 0x3262504d120c51a5922082),(313,p 0x325a5045120c51a58e1882),(1250,p 0xf18c61238a1082),(312,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step3753 : Forces 13 101 6 [2,0,0,0,1,0,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step9638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9639⟩, step9640⟩, step9641⟩, True.intro⟩, step9642⟩, step9643⟩, True.intro⟩, step9644⟩, step9645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3754 : Forces 13 101 6 [2,0,0,0,1,0,0,0,5,0,3,4] [] Required := by
  refine priced 125 [(1,p 0xc98a49955324c51e69a3082),(7,p 0xc98a49955324c51e6962882),(1,p 0xc98a4994d324c51e6962882),(6,p 0xc98a49344f1cc51658e1882),(3,p 0x739c38a1082)] ?_
  decide +kernel

theorem step3755 : Forces 13 101 6 [2,0,0,0,1,0,0,0,0,5,3,4] [] Required := by
  refine priced 10003 [(227,p 0x65965120c51e6962882),(228,p 0x65955120c51e6962882),(454,p 0x6554511cc51a58e1882),(455,p 0x65344f1cc51648e1882),(1363,p 0x44f18c61238a1082)] ?_
  decide +kernel

theorem step1261 : Forces 13 101 5 [2,0,0,0,1,0,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step3747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3748⟩, step3749⟩, step3750⟩, True.intro⟩, step3751⟩, step3752⟩, step3753⟩, step3754⟩, step3755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311 : Forces 13 101 4 [2,0,0,0,1,0,0,0,0,0,3,0] [] Required := by
  refine splitGap ?_ step1252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1253⟩, step1254⟩, step1255⟩, True.intro⟩, step1256⟩, step1257⟩, step1258⟩, step1259⟩, step1260⟩, True.intro⟩, step1261⟩
  decide +kernel

theorem step1262 : Forces 13 101 5 [2,0,0,0,1,0,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594d320c51e5962882),(1,p 0x6596534d11cc51a4922082),(1,p 0x6594d344f18c51638e1882)] ?_
  decide +kernel

theorem step3756 : Forces 13 101 6 [2,4,0,0,1,0,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step3757 : Forces 13 101 6 [2,4,5,0,1,0,0,0,0,0,0,3] [] Required := by
  refine priced 9 [(1,p 0x1965955344831468a41852082902),(1,p 0xcaa9a279a318a),(1,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step3758 : Forces 13 101 6 [2,4,0,5,1,0,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 3 5 6 ?_
  decide +kernel

theorem step3759 : Forces 13 101 6 [2,4,0,0,1,5,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 4 6 6 ?_
  decide +kernel

end Pure13L101
