import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42877 : Forces 14 118 11 [3,1,0,0,9,8,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step42878 : Forces 14 118 11 [3,1,10,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730939478c41862082902),(1,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step42879 : Forces 14 118 11 [3,1,0,10,9,8,0,0,6,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step81935 : Forces 14 118 12 [3,1,0,0,9,8,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81936 : Forces 14 118 12 [3,1,11,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa497290714830941478c41862083102),(357,p 0x36d9aa495290712830941478c41862082902),(1072,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step81937 : Forces 14 118 12 [3,1,0,11,9,8,10,0,6,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907128309414420834618830c2),(2,p 0x1b6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step81938 : Forces 14 118 12 [3,1,0,0,9,8,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step81939 : Forces 14 118 12 [3,1,0,0,9,8,10,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step81940 : Forces 14 118 12 [3,1,0,0,9,8,10,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42880 : Forces 14 118 11 [3,1,0,0,9,8,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81936⟩, step81937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81938⟩, True.intro⟩, step81939⟩, step81940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42881 : Forces 14 118 11 [3,1,0,0,9,8,0,10,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step42882 : Forces 14 118 11 [3,1,0,0,9,8,0,0,6,10,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0x6cd5a86ad26d528e612728f34618830c2),(625,p 0x6cd5a86ad25d524e610728f34518828c2),(417,p 0x356b2678e73091c318818c2)] ?_
  decide +kernel

theorem step42883 : Forces 14 118 11 [3,1,0,0,9,8,0,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22626 : Forces 14 118 10 [3,1,0,0,9,8,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42878⟩, step42879⟩, True.intro⟩, True.intro⟩, step42880⟩, step42881⟩, True.intro⟩, step42882⟩, step42883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42884 : Forces 14 118 11 [3,1,0,0,0,8,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step42885 : Forces 14 118 11 [3,1,10,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step81941 : Forces 14 118 12 [3,1,0,10,0,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81942 : Forces 14 118 12 [3,1,11,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(580,p 0x36d9aa49529071283111ca40c51862882942),(434,p 0x6d72949264a0e21061a2948),(435,p 0xdae52924c841c314a),(435,p 0xdaa52924c841c314a)] ?_
  decide +kernel

theorem step81943 : Forces 14 118 12 [3,1,0,10,11,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128309414420834618828c2),(1,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step81944 : Forces 14 118 12 [3,1,0,10,0,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step81945 : Forces 14 118 12 [3,1,0,10,0,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step130203 : Forces 14 118 13 [3,1,0,10,0,8,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130204 : Forces 14 118 13 [3,1,12,10,0,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step159238 : Forces 14 118 14 [3,1,0,10,12,8,9,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159239 : Forces 14 118 14 [3,1,13,10,12,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step159240 : Forces 14 118 14 [3,1,0,10,12,8,9,13,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step159241 : Forces 14 118 14 [3,1,0,10,12,8,9,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step130205 : Forces 14 118 13 [3,1,0,10,12,8,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159240⟩, True.intro⟩, step159241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130206 : Forces 14 118 13 [3,1,0,10,0,8,9,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step130207 : Forces 14 118 13 [3,1,0,10,0,8,9,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81946 : Forces 14 118 12 [3,1,0,10,0,8,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130204⟩, True.intro⟩, step130205⟩, True.intro⟩, True.intro⟩, step130206⟩, True.intro⟩, step130207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42886 : Forces 14 118 11 [3,1,0,10,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81942⟩, True.intro⟩, step81943⟩, True.intro⟩, True.intro⟩, step81944⟩, True.intro⟩, step81945⟩, step81946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81947 : Forces 14 118 12 [3,1,0,0,10,8,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step81948 : Forces 14 118 12 [3,1,11,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa497290714830941478c41862083102),(357,p 0x36d9aa495290712830941478c41862082902),(1072,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step81949 : Forces 14 118 12 [3,1,0,11,10,8,9,0,6,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128309414420834618828c2),(1,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step81950 : Forces 14 118 12 [3,1,0,0,10,8,9,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step81951 : Forces 14 118 12 [3,1,0,0,10,8,9,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step81952 : Forces 14 118 12 [3,1,0,0,10,8,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step42887 : Forces 14 118 11 [3,1,0,0,10,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81948⟩, step81949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81950⟩, True.intro⟩, step81951⟩, step81952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81953 : Forces 14 118 12 [3,1,0,0,0,8,9,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step81954 : Forces 14 118 12 [3,1,11,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step130208 : Forces 14 118 13 [3,1,0,11,0,8,9,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130209 : Forces 14 118 13 [3,1,12,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step130210 : Forces 14 118 13 [3,1,0,11,12,8,9,10,6,0,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x6db354918a40a51c528c34618830c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step130211 : Forces 14 118 13 [3,1,0,11,0,8,9,10,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130212 : Forces 14 118 13 [3,1,0,11,0,8,9,10,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step81955 : Forces 14 118 12 [3,1,0,11,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130209⟩, True.intro⟩, step130210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130211⟩, step130212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81956 : Forces 14 118 12 [3,1,0,0,11,8,9,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step81957 : Forces 14 118 12 [3,1,0,0,0,8,9,10,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step81958 : Forces 14 118 12 [3,1,0,0,0,8,9,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step42888 : Forces 14 118 11 [3,1,0,0,0,8,9,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81954⟩, step81955⟩, step81956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81957⟩, step81958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81959 : Forces 14 118 12 [3,1,0,0,0,8,9,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step81960 : Forces 14 118 12 [3,1,11,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step81961 : Forces 14 118 12 [3,1,0,11,0,8,9,0,6,10,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step81962 : Forces 14 118 12 [3,1,0,0,11,8,9,0,6,10,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x366ad435692a520e250610828f2c518828c2),(344,p 0x366ad435692a520e250610828d2c518820c2),(345,p 0x316b1284091c318818c2)] ?_
  decide +kernel

theorem step81963 : Forces 14 118 12 [3,1,0,0,0,8,9,11,6,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step81964 : Forces 14 118 12 [3,1,0,0,0,8,9,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step42889 : Forces 14 118 11 [3,1,0,0,0,8,9,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step81959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81960⟩, step81961⟩, step81962⟩, True.intro⟩, True.intro⟩, step81963⟩, True.intro⟩, True.intro⟩, step81964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42890 : Forces 14 118 11 [3,1,0,0,0,8,9,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step22627 : Forces 14 118 10 [3,1,0,0,0,8,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42885⟩, step42886⟩, step42887⟩, True.intro⟩, True.intro⟩, step42888⟩, True.intro⟩, step42889⟩, step42890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42891 : Forces 14 118 11 [3,1,0,0,0,8,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42892 : Forces 14 118 11 [3,1,10,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step81965 : Forces 14 118 12 [3,1,0,10,0,8,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step81966 : Forces 14 118 12 [3,1,11,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step81967 : Forces 14 118 12 [3,1,0,10,11,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x36d9aa48d520a94730939441c834618830c2),(351,p 0x36d9aa48d520a92730939439c834618830c2),(526,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step130213 : Forces 14 118 13 [3,1,0,10,0,8,11,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130214 : Forces 14 118 13 [3,1,12,10,0,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step130215 : Forces 14 118 13 [3,1,0,10,12,8,11,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step130216 : Forces 14 118 13 [3,1,0,10,0,8,11,9,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130217 : Forces 14 118 13 [3,1,0,10,0,8,11,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step81968 : Forces 14 118 12 [3,1,0,10,0,8,11,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130214⟩, True.intro⟩, step130215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130216⟩, step130217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81969 : Forces 14 118 12 [3,1,0,10,0,8,0,9,6,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step130218 : Forces 14 118 13 [3,1,0,10,0,8,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130219 : Forces 14 118 13 [3,1,12,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130220 : Forces 14 118 13 [3,1,0,10,12,8,0,9,6,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159242 : Forces 14 118 14 [3,1,0,10,0,8,12,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159243 : Forces 14 118 14 [3,1,13,10,0,8,12,9,6,0,11,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step159244 : Forces 14 118 14 [3,1,0,10,13,8,12,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159245 : Forces 14 118 14 [3,1,0,10,0,8,12,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step130221 : Forces 14 118 13 [3,1,0,10,0,8,12,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159243⟩, True.intro⟩, step159244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130222 : Forces 14 118 13 [3,1,0,10,0,8,0,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step81970 : Forces 14 118 12 [3,1,0,10,0,8,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130219⟩, True.intro⟩, step130220⟩, True.intro⟩, step130221⟩, True.intro⟩, True.intro⟩, step130222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42893 : Forces 14 118 11 [3,1,0,10,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81966⟩, True.intro⟩, step81967⟩, True.intro⟩, step81968⟩, True.intro⟩, True.intro⟩, step81969⟩, step81970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42894 : Forces 14 118 11 [3,1,0,0,10,8,0,9,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step81971 : Forces 14 118 12 [3,1,0,0,0,8,10,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step81972 : Forces 14 118 12 [3,1,11,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step130223 : Forces 14 118 13 [3,1,0,11,0,8,10,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130224 : Forces 14 118 13 [3,1,12,11,0,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step130225 : Forces 14 118 13 [3,1,0,11,12,8,10,9,6,0,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x6db354918a40a51c528c34618830c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step130226 : Forces 14 118 13 [3,1,0,11,0,8,10,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step130227 : Forces 14 118 13 [3,1,0,11,0,8,10,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step81973 : Forces 14 118 12 [3,1,0,11,0,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130224⟩, True.intro⟩, step130225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130226⟩, step130227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81974 : Forces 14 118 12 [3,1,0,0,11,8,10,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step81975 : Forces 14 118 12 [3,1,0,0,0,8,10,9,6,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step81976 : Forces 14 118 12 [3,1,0,0,0,8,10,9,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42895 : Forces 14 118 11 [3,1,0,0,0,8,10,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81972⟩, step81973⟩, step81974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step81975⟩, step81976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42896 : Forces 14 118 11 [3,1,0,0,0,8,0,9,6,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42897 : Forces 14 118 11 [3,1,0,0,0,8,0,9,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step22628 : Forces 14 118 10 [3,1,0,0,0,8,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42892⟩, step42893⟩, step42894⟩, True.intro⟩, step42895⟩, True.intro⟩, True.intro⟩, step42896⟩, step42897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22629 : Forces 14 118 10 [3,1,0,0,0,8,0,0,6,9,0,5,2] [] Required := by
  refine priced 10005 [(233,p 0xd9ab50d5a4caa51cc4cf34618828c2),(232,p 0xd9ab50d5a4aaa49cc44d2c518828c2),(349,p 0xd9ab50d5a4aaa49cc3cd2c518828c2),(233,p 0xd9ab50d5a4aaa49cc3cd2c518820c2),(116,p 0xb5ac99e39cc3491c318818c2),(232,p 0x739c294a)] ?_
  decide +kernel

theorem step42898 : Forces 14 118 11 [3,1,0,0,0,8,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step42899 : Forces 14 118 11 [3,1,10,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step81977 : Forces 14 118 12 [3,1,0,10,0,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step81978 : Forces 14 118 12 [3,1,11,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c294a)] ?_
  decide +kernel

theorem step130228 : Forces 14 118 13 [3,1,0,10,11,8,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step130229 : Forces 14 118 13 [3,1,12,10,11,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159246 : Forces 14 118 14 [3,1,0,10,11,8,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159247 : Forces 14 118 14 [3,1,13,10,11,8,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159248 : Forces 14 118 14 [3,1,0,10,11,8,12,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159249 : Forces 14 118 14 [3,1,0,10,11,8,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step130230 : Forces 14 118 13 [3,1,0,10,11,8,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159248⟩, True.intro⟩, step159249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159250 : Forces 14 118 14 [3,1,0,10,11,8,0,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159251 : Forces 14 118 14 [3,1,13,10,11,8,0,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159252 : Forces 14 118 14 [3,1,0,10,11,8,13,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step159253 : Forces 14 118 14 [3,1,0,10,11,8,0,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step130231 : Forces 14 118 13 [3,1,0,10,11,8,0,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159252⟩, True.intro⟩, True.intro⟩, step159253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130232 : Forces 14 118 13 [3,1,0,10,11,8,0,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step81979 : Forces 14 118 12 [3,1,0,10,11,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130230⟩, step130231⟩, True.intro⟩, step130232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130233 : Forces 14 118 13 [3,1,0,10,0,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130234 : Forces 14 118 13 [3,1,12,10,0,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159254 : Forces 14 118 14 [3,1,0,10,12,8,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159255 : Forces 14 118 14 [3,1,13,10,12,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159256 : Forces 14 118 14 [3,1,0,10,12,8,11,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159257 : Forces 14 118 14 [3,1,0,10,12,8,11,0,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step130235 : Forces 14 118 13 [3,1,0,10,12,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159256⟩, True.intro⟩, step159257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159258 : Forces 14 118 14 [3,1,0,10,0,8,11,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159259 : Forces 14 118 14 [3,1,13,10,0,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159260 : Forces 14 118 14 [3,1,0,10,13,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159261 : Forces 14 118 14 [3,1,0,10,0,8,11,12,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step130236 : Forces 14 118 13 [3,1,0,10,0,8,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159259⟩, True.intro⟩, step159260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130237 : Forces 14 118 13 [3,1,0,10,0,8,11,0,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81980 : Forces 14 118 12 [3,1,0,10,0,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130234⟩, True.intro⟩, step130235⟩, True.intro⟩, True.intro⟩, step130236⟩, True.intro⟩, step130237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130238 : Forces 14 118 13 [3,1,0,10,0,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130239 : Forces 14 118 13 [3,1,12,10,0,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159262 : Forces 14 118 14 [3,1,0,10,12,8,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159263 : Forces 14 118 14 [3,1,13,10,12,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159264 : Forces 14 118 14 [3,1,0,10,12,8,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step159265 : Forces 14 118 14 [3,1,0,10,12,8,0,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step130240 : Forces 14 118 13 [3,1,0,10,12,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159264⟩, True.intro⟩, True.intro⟩, step159265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159266 : Forces 14 118 14 [3,1,0,10,0,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159267 : Forces 14 118 14 [3,1,13,10,0,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159268 : Forces 14 118 14 [3,1,0,10,13,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159269 : Forces 14 118 14 [3,1,0,10,0,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step130241 : Forces 14 118 13 [3,1,0,10,0,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159267⟩, True.intro⟩, step159268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130242 : Forces 14 118 13 [3,1,0,10,0,8,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81981 : Forces 14 118 12 [3,1,0,10,0,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130239⟩, True.intro⟩, step130240⟩, True.intro⟩, step130241⟩, True.intro⟩, True.intro⟩, step130242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81982 : Forces 14 118 12 [3,1,0,10,0,8,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42900 : Forces 14 118 11 [3,1,0,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81978⟩, True.intro⟩, step81979⟩, True.intro⟩, step81980⟩, step81981⟩, True.intro⟩, step81982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81983 : Forces 14 118 12 [3,1,0,0,10,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step81984 : Forces 14 118 12 [3,1,11,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(667,p 0x1b35492a990730739468a41852082102),(1333,p 0xb94a4933c73982108),(3333,p 0x44739c2108)] ?_
  decide +kernel

theorem step130243 : Forces 14 118 13 [3,1,0,11,10,8,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step130244 : Forces 14 118 13 [3,1,12,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159270 : Forces 14 118 14 [3,1,0,11,10,8,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159271 : Forces 14 118 14 [3,1,13,11,10,8,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180400 : Forces 14 118 16 [3,1,0,11,10,8,12,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180401 : Forces 14 118 16 [3,1,15,11,10,8,12,13,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180402 : Forces 14 118 16 [3,1,0,11,10,8,12,13,6,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step172970 : Forces 14 118 15 [3,1,0,11,10,8,12,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159272 : Forces 14 118 14 [3,1,0,11,10,8,12,13,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172970
  decide +kernel

theorem step159273 : Forces 14 118 14 [3,1,0,11,10,8,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step130245 : Forces 14 118 13 [3,1,0,11,10,8,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159272⟩, True.intro⟩, step159273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130246 : Forces 14 118 13 [3,1,0,11,10,8,0,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step130247 : Forces 14 118 13 [3,1,0,11,10,8,0,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step81985 : Forces 14 118 12 [3,1,0,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130245⟩, step130246⟩, True.intro⟩, step130247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130248 : Forces 14 118 13 [3,1,0,0,10,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130249 : Forces 14 118 13 [3,1,12,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159274 : Forces 14 118 14 [3,1,0,12,10,8,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159275 : Forces 14 118 14 [3,1,13,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159276 : Forces 14 118 14 [3,1,0,12,10,8,11,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159277 : Forces 14 118 14 [3,1,0,12,10,8,11,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130250 : Forces 14 118 13 [3,1,0,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159276⟩, True.intro⟩, step159277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130251 : Forces 14 118 13 [3,1,0,0,10,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step130252 : Forces 14 118 13 [3,1,0,0,10,8,11,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step81986 : Forces 14 118 12 [3,1,0,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130249⟩, step130250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130251⟩, True.intro⟩, step130252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130253 : Forces 14 118 13 [3,1,0,0,10,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130254 : Forces 14 118 13 [3,1,12,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159278 : Forces 14 118 14 [3,1,0,12,10,8,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159279 : Forces 14 118 14 [3,1,13,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159280 : Forces 14 118 14 [3,1,0,12,10,8,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step159281 : Forces 14 118 14 [3,1,0,12,10,8,0,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step130255 : Forces 14 118 13 [3,1,0,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159280⟩, True.intro⟩, True.intro⟩, step159281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159282 : Forces 14 118 14 [3,1,0,0,10,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159283 : Forces 14 118 14 [3,1,13,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159284 : Forces 14 118 14 [3,1,0,13,10,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159285 : Forces 14 118 14 [3,1,0,0,10,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step130256 : Forces 14 118 13 [3,1,0,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159283⟩, step159284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130257 : Forces 14 118 13 [3,1,0,0,10,8,0,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step81987 : Forces 14 118 12 [3,1,0,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130254⟩, step130255⟩, True.intro⟩, True.intro⟩, step130256⟩, True.intro⟩, True.intro⟩, step130257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81988 : Forces 14 118 12 [3,1,0,0,10,8,0,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step42901 : Forces 14 118 11 [3,1,0,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81984⟩, step81985⟩, True.intro⟩, True.intro⟩, step81986⟩, step81987⟩, True.intro⟩, step81988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81989 : Forces 14 118 12 [3,1,0,0,0,8,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step81990 : Forces 14 118 12 [3,1,11,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0xb94a49321071a58841842082102),(1,p 0xb94a49321071a2108),(1,p 0x529421081a2108),(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step130258 : Forces 14 118 13 [3,1,0,11,0,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130259 : Forces 14 118 13 [3,1,12,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159286 : Forces 14 118 14 [3,1,0,11,12,8,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159287 : Forces 14 118 14 [3,1,13,11,12,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159288 : Forces 14 118 14 [3,1,0,11,12,8,10,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step159289 : Forces 14 118 14 [3,1,0,11,12,8,10,0,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step130260 : Forces 14 118 13 [3,1,0,11,12,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159288⟩, True.intro⟩, step159289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130261 : Forces 14 118 13 [3,1,0,11,0,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step130262 : Forces 14 118 13 [3,1,0,11,0,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step81991 : Forces 14 118 12 [3,1,0,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130259⟩, True.intro⟩, step130260⟩, True.intro⟩, True.intro⟩, step130261⟩, True.intro⟩, step130262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130263 : Forces 14 118 13 [3,1,0,0,11,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130264 : Forces 14 118 13 [3,1,12,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159290 : Forces 14 118 14 [3,1,0,12,11,8,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159291 : Forces 14 118 14 [3,1,13,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159292 : Forces 14 118 14 [3,1,0,12,11,8,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159293 : Forces 14 118 14 [3,1,0,12,11,8,10,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step130265 : Forces 14 118 13 [3,1,0,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159292⟩, True.intro⟩, step159293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130266 : Forces 14 118 13 [3,1,0,0,11,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step130267 : Forces 14 118 13 [3,1,0,0,11,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step81992 : Forces 14 118 12 [3,1,0,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130264⟩, step130265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130266⟩, True.intro⟩, step130267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130268 : Forces 14 118 13 [3,1,0,0,0,8,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step130269 : Forces 14 118 13 [3,1,12,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159294 : Forces 14 118 14 [3,1,0,12,0,8,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159295 : Forces 14 118 14 [3,1,13,12,0,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step159296 : Forces 14 118 14 [3,1,0,12,13,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159297 : Forces 14 118 14 [3,1,0,12,0,8,10,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step130270 : Forces 14 118 13 [3,1,0,12,0,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159295⟩, True.intro⟩, step159296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159298 : Forces 14 118 14 [3,1,0,0,12,8,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159299 : Forces 14 118 14 [3,1,13,0,12,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180403 : Forces 14 118 16 [3,1,0,13,12,8,10,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180404 : Forces 14 118 16 [3,1,15,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180405 : Forces 14 118 16 [3,1,0,13,12,8,10,11,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step172971 : Forces 14 118 15 [3,1,0,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step180403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159300 : Forces 14 118 14 [3,1,0,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172971
  decide +kernel

theorem step159301 : Forces 14 118 14 [3,1,0,0,12,8,10,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step130271 : Forces 14 118 13 [3,1,0,0,12,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step159298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159299⟩, step159300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130272 : Forces 14 118 13 [3,1,0,0,0,8,10,11,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step81993 : Forces 14 118 12 [3,1,0,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step130268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130269⟩, step130270⟩, step130271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81994 : Forces 14 118 12 [3,1,0,0,0,8,10,0,6,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step42902 : Forces 14 118 11 [3,1,0,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step81989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81990⟩, step81991⟩, step81992⟩, True.intro⟩, True.intro⟩, step81993⟩, True.intro⟩, step81994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42903 : Forces 14 118 11 [3,1,0,0,0,8,0,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step42904 : Forces 14 118 11 [3,1,0,0,0,8,0,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step22630 : Forces 14 118 10 [3,1,0,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step42898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42899⟩, step42900⟩, step42901⟩, True.intro⟩, step42902⟩, step42903⟩, True.intro⟩, step42904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22631 : Forces 14 118 10 [3,1,0,0,0,0,8,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step22632 : Forces 14 118 10 [3,1,9,0,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(299,p 0xdb66a9254a41c9a278a41852082902),(298,p 0xdb66a9254a41c99e68a41852082902),(746,p 0xdae52924c941c79e58841842082102),(150,p 0xbaa52924c841c7962108),(447,p 0xb94a5084207962108),(1045,p 0x2e529421081a294a)] ?_
  decide +kernel

end Pure14L118
