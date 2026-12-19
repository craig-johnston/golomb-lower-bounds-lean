import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1242 : Forces 13 101 5 [2,3,0,0,1,0,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca6990628f2c518828c2),(1,p 0xcb2cb29a688e628d24418820c2),(1,p 0xcb2ca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1243 : Forces 13 101 5 [2,3,4,0,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0x6596596554c931468c41852082902),(192,p 0x65965955344831468c41852082902),(128,p 0x196595d34cf1cc5162906),(769,p 0x1965955344f1cc5162906),(129,p 0x32cae9a289a318a),(32,p 0x32cae9a279a318a),(32,p 0x32caa9a279a318a),(96,p 0x32caa9a239ce),(32,p 0x64c5ac9a239ce),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step1244 : Forces 13 101 5 [2,3,0,4,1,0,0,0,0,0,0,0] [] Required := by
  refine collision 0 2 3 5 5 ?_
  decide +kernel

theorem step1245 : Forces 13 101 5 [2,3,0,0,1,4,0,0,0,0,0,0] [] Required := by
  refine collision 0 2 4 6 5 ?_
  decide +kernel

theorem step1246 : Forces 13 101 5 [2,3,0,0,1,0,4,0,0,0,0,0] [] Required := by
  refine priced 9998 [(256,p 0x65965964b41c992628f34518828c2),(257,p 0x6596595ca41c890628f2c518828c2),(256,p 0x65965954941c890628f2c518828c2),(257,p 0x6596554c941c78e628b2c318818c2),(512,p 0x6596554c841c78e628b1c318818c2),(1283,p 0x325ad6)] ?_
  decide +kernel

theorem step1247 : Forces 13 101 5 [2,3,0,0,1,0,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(278,p 0x65965931282a992628f34518828c2),(278,p 0x65965931282a890628f34518828c2),(277,p 0x65965931282a890628d34518828c2),(556,p 0x65965325282278e628b1c318818c2),(555,p 0x325ad6)] ?_
  decide +kernel

theorem step1248 : Forces 13 101 5 [2,3,0,0,1,0,0,0,4,0,0,0] [] Required := by
  refine priced 10000 [(187,p 0x65964c524cae992628f3c618828c2),(234,p 0x65964c524cae992628f34618828c2),(46,p 0x65964c524cae992628f34518828c2),(234,p 0x65964c524caa992628f34518828c2),(140,p 0x65964c5249a678e628b2c518828c2),(280,p 0x65964c52499e78e628b1c318818c2),(94,p 0x64c5ac39ce1c318818c2),(537,p 0x3262d6),(141,p 0x325ad6)] ?_
  decide +kernel

theorem step1249 : Forces 13 101 5 [2,3,0,0,1,0,0,0,0,4,0,0] [] Required := by
  refine priced 9999 [(563,p 0x659316a32caa890628f34518828c2),(188,p 0x659316a32caa890628f2c518828c2),(47,p 0x659316a2e9a278e628d1c318818c2),(610,p 0x659316a2a9a278e628b1c318818c2),(47,p 0x659316a2a8a278e628b1c318818c2),(141,p 0x659316a2a8a268c628b1c318818c2),(47,p 0x659316a2a89e68c628b1c318818c2),(94,p 0xcb262d444f3463142108),(117,p 0x6318)] ?_
  decide +kernel

theorem step1250 : Forces 13 101 5 [2,3,0,0,1,0,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(294,p 0x64c62ccb2caa992628f34518828c2),(294,p 0x64c62ccb2ba6890628f2c518828c2),(294,p 0x64c62ccb2ba6890628d2c518828c2),(589,p 0x64c62ccaa9a278e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step9613 : Forces 13 101 7 [2,3,0,0,1,0,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step9614 : Forces 13 101 7 [2,3,6,0,1,0,0,0,0,0,0,4] [] Required := by
  refine priced 8 [(1,p 0x1965955344831458a41852082902),(1,p 0x32aa689e318c)] ?_
  decide +kernel

theorem step9615 : Forces 13 101 7 [2,3,0,6,1,0,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(179,p 0x196596554c8314418834618828c2),(357,p 0x1965965344831439882c518828c2),(178,p 0x1965955344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step9616 : Forces 13 101 7 [2,3,0,0,1,6,0,0,0,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x1965965524e612728f34618830c2),(666,p 0x196554d11ce60e728b1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step9617 : Forces 13 101 7 [2,3,0,0,1,0,6,0,0,0,0,4] [] Required := by
  refine priced 10000 [(147,p 0x1965964b41c992628f34518828c2),(147,p 0x196595ca41c992628f34518828c2),(294,p 0x196595ca41c890628f2c518828c2),(294,p 0x1965954941c890628d2c518828c2),(589,p 0x196554c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step9618 : Forces 13 101 7 [2,3,0,0,1,0,0,6,0,0,0,4] [] Required := by
  refine priced 10003 [(143,p 0x1965931282e992629134618830c2),(143,p 0x1965931282a992628f34518828c2),(143,p 0x196592d282a890628f2c518828c2),(428,p 0x196592d2826890628d2c518828c2),(572,p 0x1965525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step9619 : Forces 13 101 7 [2,3,0,0,1,0,0,0,6,0,0,4] [] Required := by
  refine priced 9997 [(315,p 0x1964c524caa992628f34618828c2),(284,p 0x1964c524baa990628f2c518828c2),(95,p 0x1964c524baa990628d2c518828c2),(189,p 0x1964c524aa688e628d2c518828c2),(410,p 0x1964b5249a278e628b1c318818c2),(63,p 0x19294a2279a318a1c318818c2)] ?_
  decide +kernel

theorem step9620 : Forces 13 101 7 [2,3,0,0,1,0,0,0,0,6,0,4] [] Required := by
  refine priced 9998 [(263,p 0x19316a32caa990628f34618828c2),(263,p 0x19316a32caa890628f2c518828c2),(263,p 0x19316a32ba6890628f2c518828c2),(527,p 0x19316a2a9a278e628b1c318818c2),(263,p 0x19316a2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21082 : Forces 13 101 8 [2,3,0,0,1,0,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21083 : Forces 13 101 8 [2,3,7,0,1,0,0,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step21084 : Forces 13 101 8 [2,3,0,7,1,0,0,0,0,0,6,4] [] Required := by
  refine priced 9998 [(89,p 0x6596534c8314418834618830c2),(90,p 0x6596534c8314398834518828c2),(714,p 0x6596534c831439882c518828c2),(89,p 0x65955344831439882c518828c2),(89,p 0x6594d144731439882c518828c2),(179,p 0x294a1e318c)] ?_
  decide +kernel

theorem step21085 : Forces 13 101 8 [2,3,0,0,1,7,0,0,0,0,6,4] [] Required := by
  refine priced 10003 [(667,p 0x65965524e612728f34618830c2),(666,p 0x6554d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step48219 : Forces 13 101 9 [2,3,0,0,1,0,7,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48220 : Forces 13 101 9 [2,3,8,0,1,0,7,0,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(1,p 0x55321081a318a),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step48221 : Forces 13 101 9 [2,3,0,8,1,0,7,0,0,0,6,4] [] Required := by
  refine priced 10001 [(857,p 0x32cb24a0e4c831439882c518828c2),(286,p 0x32ca6420e44831439882c518820c2)] ?_
  decide +kernel

theorem step48222 : Forces 13 101 9 [2,3,0,0,1,8,7,0,0,0,6,4] [] Required := by
  refine priced 10001 [(43,p 0x32cb2620e31061882933c718838c2),(427,p 0x32cb2620e29061282913c718838c2),(256,p 0xcaa990838b1c318818c2),(471,p 0xcaa890838b1c318818c2),(256,p 0xca6890838b1c318818c2),(726,p 0x4a52)] ?_
  decide +kernel

theorem step98574 : Forces 13 101 10 [2,3,0,0,1,0,7,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step98575 : Forces 13 101 10 [2,3,9,0,1,0,7,8,0,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e44831468a41852082902),(555,p 0x1964a4a04a4e44831468a41852082902),(1111,p 0x1525291a318a)] ?_
  decide +kernel

theorem step98576 : Forces 13 101 10 [2,3,0,9,1,0,7,8,0,0,6,4] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98577 : Forces 13 101 10 [2,3,0,0,1,9,7,8,0,0,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98578 : Forces 13 101 10 [2,3,0,0,1,0,7,8,9,0,6,4] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step98579 : Forces 13 101 10 [2,3,0,0,1,0,7,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step48223 : Forces 13 101 9 [2,3,0,0,1,0,7,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step98574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98575⟩, step98576⟩, True.intro⟩, step98577⟩, True.intro⟩, True.intro⟩, step98578⟩, step98579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98580 : Forces 13 101 10 [2,3,0,0,1,0,7,0,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251785 : Forces 13 101 12 [2,3,9,0,1,0,7,0,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251786 : Forces 13 101 12 [2,3,9,11,1,0,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step251787 : Forces 13 101 12 [2,3,9,0,1,11,7,0,8,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step251788 : Forces 13 101 12 [2,3,9,0,1,0,7,11,8,0,6,4] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step251789 : Forces 13 101 12 [2,3,9,0,1,0,7,0,8,11,6,4] [] Required := by
  refine priced 10003 [(435,p 0x2e520e44831468a41852082902),(435,p 0x2a4a0e3c731458a41852082902),(1304,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step164596 : Forces 13 101 11 [2,3,9,0,1,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step251785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251786⟩, True.intro⟩, step251787⟩, True.intro⟩, step251788⟩, True.intro⟩, step251789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98581 : Forces 13 101 10 [2,3,9,0,1,0,7,0,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step164596
  decide +kernel

theorem step98582 : Forces 13 101 10 [2,3,0,9,1,0,7,0,8,0,6,4] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98583 : Forces 13 101 10 [2,3,0,0,1,9,7,0,8,0,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98584 : Forces 13 101 10 [2,3,0,0,1,0,7,9,8,0,6,4] [] Required := by
  refine priced 40 [(1,p 0x19314918a40a51c992628f34618828c2),(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xc98a48c520990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step98585 : Forces 13 101 10 [2,3,0,0,1,0,7,0,8,9,6,4] [] Required := by
  refine priced 10000 [(294,p 0x64a41c992628f34518828c2),(294,p 0x5c941c890628f2c518828c2),(294,p 0x5c941c890628d2c518828c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step48224 : Forces 13 101 9 [2,3,0,0,1,0,7,0,8,0,6,4] [] Required := by
  refine splitGap ?_ step98580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98581⟩, step98582⟩, True.intro⟩, step98583⟩, True.intro⟩, step98584⟩, True.intro⟩, step98585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48225 : Forces 13 101 9 [2,3,0,0,1,0,7,0,0,8,6,4] [] Required := by
  refine priced 10001 [(556,p 0x1964a41c890628f2c518828c2),(277,p 0x1954941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21086 : Forces 13 101 8 [2,3,0,0,1,0,7,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step48219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48220⟩, step48221⟩, True.intro⟩, step48222⟩, True.intro⟩, step48223⟩, step48224⟩, step48225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48226 : Forces 13 101 9 [2,3,0,0,1,0,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step48227 : Forces 13 101 9 [2,3,8,0,1,0,0,7,0,0,6,4] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step48228 : Forces 13 101 9 [2,3,0,8,1,0,0,7,0,0,6,4] [] Required := by
  refine priced 10001 [(857,p 0x32c9894134c831439882c518828c2),(286,p 0x32c92941144831439882c518820c2)] ?_
  decide +kernel

theorem step48229 : Forces 13 101 9 [2,3,0,0,1,8,0,7,0,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x32c98941524e612728f34618828c2),(715,p 0x194c94a088e730b1c318818c2),(714,p 0x5294)] ?_
  decide +kernel

theorem step98586 : Forces 13 101 10 [2,3,0,0,1,0,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step98587 : Forces 13 101 10 [2,3,9,0,1,0,8,7,0,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e44831468a41852082902),(555,p 0x1964a4a04a4e44831468a41852082902),(1111,p 0x1525291a318a)] ?_
  decide +kernel

theorem step98588 : Forces 13 101 10 [2,3,0,9,1,0,8,7,0,0,6,4] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98589 : Forces 13 101 10 [2,3,0,0,1,9,8,7,0,0,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98590 : Forces 13 101 10 [2,3,0,0,1,0,8,7,9,0,6,4] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step98591 : Forces 13 101 10 [2,3,0,0,1,0,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step48230 : Forces 13 101 9 [2,3,0,0,1,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step98586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98587⟩, step98588⟩, True.intro⟩, step98589⟩, True.intro⟩, True.intro⟩, step98590⟩, step98591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48231 : Forces 13 101 9 [2,3,0,0,1,0,0,7,8,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step98592 : Forces 13 101 10 [2,3,0,0,1,0,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step98593 : Forces 13 101 10 [2,3,9,0,1,0,0,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step98594 : Forces 13 101 10 [2,3,0,9,1,0,0,7,0,8,6,4] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98595 : Forces 13 101 10 [2,3,0,0,1,9,0,7,0,8,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98596 : Forces 13 101 10 [2,3,0,0,1,0,9,7,0,8,6,4] [] Required := by
  refine priced 10000 [(833,p 0xc98940a49c890628f2c518828c2),(417,p 0x5494a078e628b1c318818c2),(417,p 0x94a478e628b1c318818c2)] ?_
  decide +kernel

theorem step98597 : Forces 13 101 10 [2,3,0,0,1,0,0,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step48232 : Forces 13 101 9 [2,3,0,0,1,0,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step98592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98593⟩, step98594⟩, True.intro⟩, step98595⟩, step98596⟩, True.intro⟩, step98597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21087 : Forces 13 101 8 [2,3,0,0,1,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step48226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48227⟩, step48228⟩, True.intro⟩, step48229⟩, step48230⟩, True.intro⟩, step48231⟩, step48232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48233 : Forces 13 101 9 [2,3,0,0,1,0,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48234 : Forces 13 101 9 [2,3,8,0,1,0,0,0,7,0,6,4] [] Required := by
  refine priced 9998 [(345,p 0x3262925d344831468a41852082902),(689,p 0x32629255344831468a41852082902),(345,p 0x325a924d13c73142908),(690,p 0x294a2679a318a)] ?_
  decide +kernel

theorem step48235 : Forces 13 101 9 [2,3,0,8,1,0,0,0,7,0,6,4] [] Required := by
  refine priced 10001 [(857,p 0x3262926534c831439882c518828c2),(286,p 0x3262924d144831439882c518820c2)] ?_
  decide +kernel

theorem step48236 : Forces 13 101 9 [2,3,0,0,1,8,0,0,7,0,6,4] [] Required := by
  refine priced 10000 [(714,p 0x32629265524e612728f34618828c2),(715,p 0x3252924cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step98598 : Forces 13 101 10 [2,3,0,0,1,0,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step251790 : Forces 13 101 12 [2,3,9,0,1,0,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251791 : Forces 13 101 12 [2,3,9,11,1,0,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step251792 : Forces 13 101 12 [2,3,9,0,1,11,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step251793 : Forces 13 101 12 [2,3,9,0,1,0,8,11,7,0,6,4] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e4c931478c41862083102),(3,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step251794 : Forces 13 101 12 [2,3,9,0,1,0,8,0,7,11,6,4] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e3c731458a41852082902),(2222,p 0x26420e3c63142908),(555,p 0x42103463142908)] ?_
  decide +kernel

theorem step164597 : Forces 13 101 11 [2,3,9,0,1,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step251790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251791⟩, True.intro⟩, step251792⟩, True.intro⟩, step251793⟩, True.intro⟩, step251794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98599 : Forces 13 101 10 [2,3,9,0,1,0,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step164597
  decide +kernel

theorem step98600 : Forces 13 101 10 [2,3,0,9,1,0,8,0,7,0,6,4] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step98601 : Forces 13 101 10 [2,3,0,0,1,9,8,0,7,0,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step98602 : Forces 13 101 10 [2,3,0,0,1,0,8,9,7,0,6,4] [] Required := by
  refine priced 49 [(2,p 0x19314918a40b51c992628f34618828c2),(1,p 0xc98a48c520990628d2c518828c2),(2,p 0xc98a48c520990628d2c518820c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step98603 : Forces 13 101 10 [2,3,0,0,1,0,8,0,7,9,6,4] [] Required := by
  refine priced 10002 [(741,p 0x64941c890628f2c518828c2),(370,p 0x4c841c78e628d1c318818c2),(741,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step48237 : Forces 13 101 9 [2,3,0,0,1,0,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step98598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98599⟩, step98600⟩, True.intro⟩, step98601⟩, True.intro⟩, step98602⟩, True.intro⟩, step98603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48238 : Forces 13 101 9 [2,3,0,0,1,0,0,8,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step48239 : Forces 13 101 9 [2,3,0,0,1,0,0,0,7,8,6,4] [] Required := by
  refine priced 10002 [(75,p 0xcaa990628f34518828c2),(298,p 0xcaa990628f2c518828c2),(75,p 0xca6990628f2c518828c2),(74,p 0xca6890628f2c518828c2),(299,p 0xca6890628d2c518828c2),(75,p 0xaa2890628d2c518818c2),(149,p 0x9a278e628d1c318818c2),(373,p 0x8a278e628b1c318818c2),(149,p 0x89e78c628b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step21088 : Forces 13 101 8 [2,3,0,0,1,0,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step48233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48234⟩, step48235⟩, True.intro⟩, step48236⟩, step48237⟩, step48238⟩, True.intro⟩, step48239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21089 : Forces 13 101 8 [2,3,0,0,1,0,0,0,0,7,6,4] [] Required := by
  refine priced 10000 [(833,p 0x32ca6890628f2c518828c2),(834,p 0x2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step9621 : Forces 13 101 7 [2,3,0,0,1,0,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step21082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21083⟩, step21084⟩, True.intro⟩, step21085⟩, step21086⟩, step21087⟩, step21088⟩, step21089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3746 : Forces 13 101 6 [2,3,0,0,1,0,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step9613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9614⟩, step9615⟩, True.intro⟩, step9616⟩, step9617⟩, step9618⟩, step9619⟩, step9620⟩, step9621⟩, True.intro⟩
  decide +kernel

theorem step1251 : Forces 13 101 5 [2,3,0,0,1,0,0,0,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step3746
  decide +kernel

theorem step303 : Forces 13 101 4 [2,3,0,0,1,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step1242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1243⟩, step1244⟩, True.intro⟩, step1245⟩, step1246⟩, step1247⟩, step1248⟩, step1249⟩, step1250⟩, step1251⟩
  decide +kernel

theorem step304 : Forces 13 101 4 [2,0,3,0,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(449,p 0xcb2cb2caa992628d1883162882),(192,p 0xcb2cb2aa6890628d1883162882),(128,p 0xcb2cae9a678e628b14830e1882),(769,p 0xcb2caa9a278e628b14830e1882),(129,p 0x196574d144d18c50e1882),(32,p 0x196574d13cd18c50e1882),(32,p 0x196554d13cd18c50e1882),(96,p 0x196554d11ce70e1882),(32,p 0x3262d64d11ce70e1882),(737,p 0x325ad6)] ?_
  decide +kernel

theorem step305 : Forces 13 101 4 [2,0,0,3,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(270,p 0xcb2cb2cae990628831079a3082),(361,p 0xcb2cb2ca699062873105962882),(270,p 0xcb2cb2ca689062873105962882),(90,p 0xcb2cb29a688e62873105962882),(180,p 0xcb2c92948f18c60a1082),(30,p 0xcb262941ce70a1082),(180,p 0xcb252941ce70a1082)] ?_
  decide +kernel

theorem step306 : Forces 13 101 4 [2,0,0,0,1,3,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(64,p 0xcb2cb2caa49cc24e52269a3082),(191,p 0xcb2cb2caa49cc24e51e69a3082),(95,p 0xcb2cb2caa49cc24e51e6962882),(64,p 0xcb2cb2ca649cc24e51e6962882),(191,p 0xcb2cb2ca649cc20e51a6962882),(32,p 0xcb2cb29a239cc1ce51a38e1882),(924,p 0xcb2caa9a239cc1ce51a38e1882),(31,p 0xcb2caa99e39cc1ce51a38e1882),(160,p 0x196554c842038e1882),(31,p 0xcb2529421080a1082)] ?_
  decide +kernel

theorem step307 : Forces 13 101 4 [2,0,0,0,1,0,3,0,0,0,0,0] [] Required := by
  refine priced 9998 [(256,p 0xcb2cb2c96839324c51e6962882),(257,p 0xcb2cb2b94839120c51e5962882),(256,p 0xcb2cb2a92839120c51e5962882),(257,p 0xcb2caa992838f1cc51658e1882),(512,p 0xcb2caa990838f1cc51638e1882),(770,p 0x64b5ac1084),(513,p 0x325ad6)] ?_
  decide +kernel

theorem step308 : Forces 13 101 4 [2,0,0,0,1,0,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(278,p 0xcb2cb2625055324c51e6962882),(278,p 0xcb2cb2625055120c51e6962882),(277,p 0xcb2cb2625055120c51a6962882),(556,p 0xcb2ca64a5044f1cc51638e1882),(555,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step309 : Forces 13 101 4 [2,0,0,0,1,0,0,0,3,0,0,0] [] Required := by
  refine priced 10001 [(187,p 0xcb2c98a4995d324c51e79a2882),(234,p 0xcb2c98a4995d324c51e69a2882),(46,p 0xcb2c98a4995d324c51e6962882),(234,p 0xcb2c98a49955324c51e6962882),(140,p 0xcb2c98a4934cf1cc5165962882),(280,p 0xcb2c98a4933cf1cc51638e1882),(94,p 0xc98b58739c38e1882),(537,p 0x19316b0a1082),(141,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step310 : Forces 13 101 4 [2,0,0,0,1,0,0,0,0,3,0,0] [] Required := by
  refine priced 9999 [(563,p 0xcb262d465955120c51e6962882),(188,p 0xcb262d465955120c51e5962882),(47,p 0xcb262d45d344f1cc51a38e1882),(610,p 0xcb262d455344f1cc51638e1882),(47,p 0xcb262d455144f1cc51638e1882),(141,p 0xcb262d455144d18c51638e1882),(47,p 0xcb262d45513cd18c51638e1882),(94,p 0x659316a2279a318a10840a1082),(117,p 0x318c0a1082)] ?_
  decide +kernel

end Pure13L101
