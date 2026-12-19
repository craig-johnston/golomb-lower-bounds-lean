import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33174 : Forces 13 101 9 [1,3,7,0,0,6,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step33175 : Forces 13 101 9 [1,3,7,8,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step33176 : Forces 13 101 9 [1,3,7,0,8,6,0,0,5,0,0,2] [] Required := by
  refine priced 10005 [(556,p 0x659314932a92730939478c41862083102),(555,p 0x32a94a4933c73982108),(556,p 0x32a94a4913c73982108),(555,p 0xcaa529244739c2108),(1111,p 0x32529444739c2108)] ?_
  decide +kernel

theorem step71221 : Forces 13 101 10 [1,3,7,0,0,6,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step71222 : Forces 13 101 10 [1,3,7,9,0,6,8,0,5,0,0,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98a495250712830f1ca40c51852882942),(967,p 0x6593149264a0e21061e3148),(968,p 0xcaa52924c841c314a),(161,p 0x62d6)] ?_
  decide +kernel

theorem step71223 : Forces 13 101 10 [1,3,7,0,9,6,8,0,5,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x32c98a495290712830841478c41852082902),(834,p 0x32a94a4884202108),(1666,p 0x64a5284210)] ?_
  decide +kernel

theorem step71224 : Forces 13 101 10 [1,3,7,0,0,6,8,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71225 : Forces 13 101 10 [1,3,7,0,0,6,8,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step71226 : Forces 13 101 10 [1,3,7,0,0,6,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33177 : Forces 13 101 9 [1,3,7,0,0,6,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71222⟩, step71223⟩, True.intro⟩, True.intro⟩, step71224⟩, True.intro⟩, step71225⟩, step71226⟩, True.intro⟩
  decide +kernel

theorem step71227 : Forces 13 101 10 [1,3,7,0,0,6,0,8,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step71228 : Forces 13 101 10 [1,3,7,9,0,6,0,8,5,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step71229 : Forces 13 101 10 [1,3,7,0,9,6,0,8,5,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step71230 : Forces 13 101 10 [1,3,7,0,0,6,9,8,5,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step71231 : Forces 13 101 10 [1,3,7,0,0,6,0,8,5,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step71232 : Forces 13 101 10 [1,3,7,0,0,6,0,8,5,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33178 : Forces 13 101 9 [1,3,7,0,0,6,0,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step71227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71228⟩, step71229⟩, True.intro⟩, step71230⟩, True.intro⟩, True.intro⟩, step71231⟩, step71232⟩, True.intro⟩
  decide +kernel

theorem step33179 : Forces 13 101 9 [1,3,7,0,0,6,0,0,5,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d255320e61e68a41842082102),(1,p 0x62d64cf1ce61a2108)] ?_
  decide +kernel

theorem step33180 : Forces 13 101 9 [1,3,7,0,0,6,0,0,5,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14660 : Forces 13 101 8 [1,3,7,0,0,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33175⟩, step33176⟩, True.intro⟩, step33177⟩, step33178⟩, True.intro⟩, step33179⟩, step33180⟩, True.intro⟩
  decide +kernel

theorem step33181 : Forces 13 101 9 [1,3,0,7,0,6,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step33182 : Forces 13 101 9 [1,3,8,7,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step71233 : Forces 13 101 10 [1,3,0,7,8,6,0,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step71234 : Forces 13 101 10 [1,3,9,7,8,6,0,0,5,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c8),(1,p 0x32c98a4934c839839ca),(1,p 0x64c5289a239cc)] ?_
  decide +kernel

theorem step71235 : Forces 13 101 10 [1,3,0,7,8,6,9,0,5,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step71236 : Forces 13 101 10 [1,3,0,7,8,6,0,9,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step71237 : Forces 13 101 10 [1,3,0,7,8,6,0,0,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step129314 : Forces 13 101 11 [1,3,0,7,8,6,0,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step129315 : Forces 13 101 11 [1,3,10,7,8,6,0,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step294899 : Forces 13 101 13 [1,3,0,7,8,6,10,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294900 : Forces 13 101 13 [1,3,12,7,8,6,10,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step294901 : Forces 13 101 13 [1,3,0,7,8,6,10,12,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294902 : Forces 13 101 13 [1,3,0,7,8,6,10,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step204102 : Forces 13 101 12 [1,3,0,7,8,6,10,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294901⟩, True.intro⟩, step294902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129316 : Forces 13 101 11 [1,3,0,7,8,6,10,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204102
  decide +kernel

theorem step129317 : Forces 13 101 11 [1,3,0,7,8,6,0,10,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129318 : Forces 13 101 11 [1,3,0,7,8,6,0,0,5,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step71238 : Forces 13 101 10 [1,3,0,7,8,6,0,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129316⟩, step129317⟩, True.intro⟩, step129318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33183 : Forces 13 101 9 [1,3,0,7,8,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71235⟩, step71236⟩, True.intro⟩, step71237⟩, step71238⟩, True.intro⟩
  decide +kernel

theorem step71239 : Forces 13 101 10 [1,3,0,7,0,6,8,0,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step71240 : Forces 13 101 10 [1,3,9,7,0,6,8,0,5,0,0,2] [] Required := by
  refine priced 10001 [(323,p 0x32c98a495250712830f1ca40c51852882942),(967,p 0x6593149264a0e21061e3148),(968,p 0xcaa52924c841c314a),(161,p 0x62d6)] ?_
  decide +kernel

theorem step129319 : Forces 13 101 11 [1,3,0,7,9,6,8,0,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step129320 : Forces 13 101 11 [1,3,10,7,9,6,8,0,5,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step129321 : Forces 13 101 11 [1,3,0,7,9,6,8,10,5,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129322 : Forces 13 101 11 [1,3,0,7,9,6,8,0,5,10,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step204103 : Forces 13 101 12 [1,3,0,7,9,6,8,0,5,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step204104 : Forces 13 101 12 [1,3,11,7,9,6,8,0,5,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step204105 : Forces 13 101 12 [1,3,0,7,9,6,8,11,5,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204106 : Forces 13 101 12 [1,3,0,7,9,6,8,0,5,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step129323 : Forces 13 101 11 [1,3,0,7,9,6,8,0,5,0,10,2] [] Required := by
  refine splitGap ?_ step204103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204105⟩, True.intro⟩, step204106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71241 : Forces 13 101 10 [1,3,0,7,9,6,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step129319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129321⟩, True.intro⟩, step129322⟩, step129323⟩, True.intro⟩
  decide +kernel

theorem step71242 : Forces 13 101 10 [1,3,0,7,0,6,8,9,5,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71243 : Forces 13 101 10 [1,3,0,7,0,6,8,0,5,9,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step129324 : Forces 13 101 11 [1,3,0,7,0,6,8,0,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step129325 : Forces 13 101 11 [1,3,10,7,0,6,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step294903 : Forces 13 101 13 [1,3,0,7,10,6,8,0,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294904 : Forces 13 101 13 [1,3,12,7,10,6,8,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step294905 : Forces 13 101 13 [1,3,0,7,10,6,8,12,5,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294906 : Forces 13 101 13 [1,3,0,7,10,6,8,0,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step204107 : Forces 13 101 12 [1,3,0,7,10,6,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step294903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294905⟩, True.intro⟩, step294906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129326 : Forces 13 101 11 [1,3,0,7,10,6,8,0,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204107
  decide +kernel

theorem step294907 : Forces 13 101 13 [1,3,0,7,0,6,8,10,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294908 : Forces 13 101 13 [1,3,12,7,0,6,8,10,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294909 : Forces 13 101 13 [1,3,0,7,12,6,8,10,5,0,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step294910 : Forces 13 101 13 [1,3,0,7,0,6,8,10,5,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step204108 : Forces 13 101 12 [1,3,0,7,0,6,8,10,5,0,9,2] [] Required := by
  refine splitGap ?_ step294907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294908⟩, True.intro⟩, step294909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129327 : Forces 13 101 11 [1,3,0,7,0,6,8,10,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204108
  decide +kernel

theorem step294911 : Forces 13 101 13 [1,3,0,7,0,6,8,0,5,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step294912 : Forces 13 101 13 [1,3,12,7,0,6,8,0,5,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step294913 : Forces 13 101 13 [1,3,0,7,12,6,8,0,5,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294914 : Forces 13 101 13 [1,3,0,7,0,6,8,12,5,10,9,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step204109 : Forces 13 101 12 [1,3,0,7,0,6,8,0,5,10,9,2] [] Required := by
  refine splitGap ?_ step294911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294912⟩, True.intro⟩, step294913⟩, True.intro⟩, True.intro⟩, step294914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129328 : Forces 13 101 11 [1,3,0,7,0,6,8,0,5,10,9,2] [] Required := by
  refine advance 10 12 ?_ step204109
  decide +kernel

theorem step71244 : Forces 13 101 10 [1,3,0,7,0,6,8,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step129324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129325⟩, True.intro⟩, step129326⟩, True.intro⟩, True.intro⟩, step129327⟩, True.intro⟩, step129328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33184 : Forces 13 101 9 [1,3,0,7,0,6,8,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step71239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71240⟩, True.intro⟩, step71241⟩, True.intro⟩, True.intro⟩, step71242⟩, True.intro⟩, step71243⟩, step71244⟩, True.intro⟩
  decide +kernel

theorem step71245 : Forces 13 101 10 [1,3,0,7,0,6,0,8,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71246 : Forces 13 101 10 [1,3,9,7,0,6,0,8,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step71247 : Forces 13 101 10 [1,3,0,7,9,6,0,8,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step71248 : Forces 13 101 10 [1,3,0,7,0,6,9,8,5,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71249 : Forces 13 101 10 [1,3,0,7,0,6,0,8,5,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129329 : Forces 13 101 11 [1,3,0,7,0,6,0,8,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129330 : Forces 13 101 11 [1,3,10,7,0,6,0,8,5,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step294915 : Forces 13 101 13 [1,3,0,7,10,6,0,8,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294916 : Forces 13 101 13 [1,3,12,7,10,6,0,8,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step294917 : Forces 13 101 13 [1,3,0,7,10,6,12,8,5,0,9,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step294918 : Forces 13 101 13 [1,3,0,7,10,6,0,8,5,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step204110 : Forces 13 101 12 [1,3,0,7,10,6,0,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step294915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294917⟩, True.intro⟩, True.intro⟩, step294918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129331 : Forces 13 101 11 [1,3,0,7,10,6,0,8,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204110
  decide +kernel

theorem step294919 : Forces 13 101 13 [1,3,0,7,0,6,10,8,5,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294920 : Forces 13 101 13 [1,3,12,7,0,6,10,8,5,0,9,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step294921 : Forces 13 101 13 [1,3,0,7,12,6,10,8,5,0,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step294922 : Forces 13 101 13 [1,3,0,7,0,6,10,8,5,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step204111 : Forces 13 101 12 [1,3,0,7,0,6,10,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step294919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294920⟩, True.intro⟩, step294921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129332 : Forces 13 101 11 [1,3,0,7,0,6,10,8,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204111
  decide +kernel

theorem step129333 : Forces 13 101 11 [1,3,0,7,0,6,0,8,5,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step71250 : Forces 13 101 10 [1,3,0,7,0,6,0,8,5,0,9,2] [] Required := by
  refine splitGap ?_ step129329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129330⟩, True.intro⟩, step129331⟩, True.intro⟩, step129332⟩, True.intro⟩, True.intro⟩, step129333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33185 : Forces 13 101 9 [1,3,0,7,0,6,0,8,5,0,0,2] [] Required := by
  refine splitGap ?_ step71245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71246⟩, True.intro⟩, step71247⟩, True.intro⟩, step71248⟩, True.intro⟩, True.intro⟩, step71249⟩, step71250⟩, True.intro⟩
  decide +kernel

theorem step71251 : Forces 13 101 10 [1,3,0,7,0,6,0,0,5,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71252 : Forces 13 101 10 [1,3,9,7,0,6,0,0,5,8,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step129334 : Forces 13 101 11 [1,3,0,7,9,6,0,0,5,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129335 : Forces 13 101 11 [1,3,10,7,9,6,0,0,5,8,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step129336 : Forces 13 101 11 [1,3,0,7,9,6,10,0,5,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step129337 : Forces 13 101 11 [1,3,0,7,9,6,0,10,5,8,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step204112 : Forces 13 101 12 [1,3,0,7,9,6,0,0,5,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step204113 : Forces 13 101 12 [1,3,11,7,9,6,0,0,5,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step415962 : Forces 13 101 15 [1,3,0,7,9,6,11,0,5,8,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step415963 : Forces 13 101 15 [1,3,14,7,9,6,11,0,5,8,10,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step415964 : Forces 13 101 15 [1,3,0,7,9,6,11,14,5,8,10,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step372804 : Forces 13 101 14 [1,3,0,7,9,6,11,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step415962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294923 : Forces 13 101 13 [1,3,0,7,9,6,11,0,5,8,10,2] [] Required := by
  refine advance 8 10 ?_ step372804
  decide +kernel

theorem step204114 : Forces 13 101 12 [1,3,0,7,9,6,11,0,5,8,10,2] [] Required := by
  refine advance 10 12 ?_ step294923
  decide +kernel

theorem step204115 : Forces 13 101 12 [1,3,0,7,9,6,0,11,5,8,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step129338 : Forces 13 101 11 [1,3,0,7,9,6,0,0,5,8,10,2] [] Required := by
  refine splitGap ?_ step204112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204114⟩, step204115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71253 : Forces 13 101 10 [1,3,0,7,9,6,0,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step129334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129336⟩, step129337⟩, True.intro⟩, True.intro⟩, step129338⟩, True.intro⟩
  decide +kernel

theorem step71254 : Forces 13 101 10 [1,3,0,7,0,6,9,0,5,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71255 : Forces 13 101 10 [1,3,0,7,0,6,0,9,5,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129339 : Forces 13 101 11 [1,3,0,7,0,6,0,0,5,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129340 : Forces 13 101 11 [1,3,10,7,0,6,0,0,5,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step129341 : Forces 13 101 11 [1,3,0,7,10,6,0,0,5,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step294924 : Forces 13 101 13 [1,3,0,7,0,6,10,0,5,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step294925 : Forces 13 101 13 [1,3,12,7,0,6,10,0,5,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step294926 : Forces 13 101 13 [1,3,0,7,12,6,10,0,5,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step294927 : Forces 13 101 13 [1,3,0,7,0,6,10,12,5,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204116 : Forces 13 101 12 [1,3,0,7,0,6,10,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step294924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294925⟩, True.intro⟩, step294926⟩, True.intro⟩, True.intro⟩, step294927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129342 : Forces 13 101 11 [1,3,0,7,0,6,10,0,5,8,9,2] [] Required := by
  refine advance 10 12 ?_ step204116
  decide +kernel

theorem step129343 : Forces 13 101 11 [1,3,0,7,0,6,0,10,5,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step71256 : Forces 13 101 10 [1,3,0,7,0,6,0,0,5,8,9,2] [] Required := by
  refine splitGap ?_ step129339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129340⟩, True.intro⟩, step129341⟩, True.intro⟩, step129342⟩, step129343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33186 : Forces 13 101 9 [1,3,0,7,0,6,0,0,5,8,0,2] [] Required := by
  refine splitGap ?_ step71251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71252⟩, True.intro⟩, step71253⟩, True.intro⟩, step71254⟩, step71255⟩, True.intro⟩, True.intro⟩, step71256⟩, True.intro⟩
  decide +kernel

theorem step71257 : Forces 13 101 10 [1,3,0,7,0,6,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71258 : Forces 13 101 10 [1,3,9,7,0,6,0,0,5,0,8,2] [] Required := by
  refine priced 9 [(2,p 0x3252924d11ce61a2948),(1,p 0x52944cf1ce61a2948),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step204117 : Forces 13 101 12 [1,3,0,7,9,6,0,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204118 : Forces 13 101 12 [1,3,11,7,9,6,0,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step294928 : Forces 13 101 13 [1,3,0,7,9,6,11,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294929 : Forces 13 101 13 [1,3,12,7,9,6,11,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step294930 : Forces 13 101 13 [1,3,0,7,9,6,11,12,5,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step294931 : Forces 13 101 13 [1,3,0,7,9,6,11,0,5,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step204119 : Forces 13 101 12 [1,3,0,7,9,6,11,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294930⟩, True.intro⟩, step294931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204120 : Forces 13 101 12 [1,3,0,7,9,6,0,11,5,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204121 : Forces 13 101 12 [1,3,0,7,9,6,0,0,5,11,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129344 : Forces 13 101 11 [1,3,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204119⟩, step204120⟩, True.intro⟩, step204121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71259 : Forces 13 101 10 [1,3,0,7,9,6,0,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129344
  decide +kernel

theorem step204122 : Forces 13 101 12 [1,3,0,7,0,6,9,0,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step204123 : Forces 13 101 12 [1,3,11,7,0,6,9,0,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step294932 : Forces 13 101 13 [1,3,0,7,11,6,9,0,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294933 : Forces 13 101 13 [1,3,12,7,11,6,9,0,5,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step294934 : Forces 13 101 13 [1,3,0,7,11,6,9,12,5,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294935 : Forces 13 101 13 [1,3,0,7,11,6,9,0,5,12,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204124 : Forces 13 101 12 [1,3,0,7,11,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step294932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294934⟩, True.intro⟩, step294935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294936 : Forces 13 101 13 [1,3,0,7,0,6,9,11,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step294937 : Forces 13 101 13 [1,3,12,7,0,6,9,11,5,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294938 : Forces 13 101 13 [1,3,0,7,12,6,9,11,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294939 : Forces 13 101 13 [1,3,0,7,0,6,9,11,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step204125 : Forces 13 101 12 [1,3,0,7,0,6,9,11,5,0,8,2] [] Required := by
  refine splitGap ?_ step294936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294937⟩, True.intro⟩, step294938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294940 : Forces 13 101 13 [1,3,0,7,0,6,9,0,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step294941 : Forces 13 101 13 [1,3,12,7,0,6,9,0,5,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step294942 : Forces 13 101 13 [1,3,0,7,12,6,9,0,5,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294943 : Forces 13 101 13 [1,3,0,7,0,6,9,12,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204126 : Forces 13 101 12 [1,3,0,7,0,6,9,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step294940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294941⟩, True.intro⟩, step294942⟩, True.intro⟩, True.intro⟩, step294943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129345 : Forces 13 101 11 [1,3,0,7,0,6,9,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step204122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204123⟩, True.intro⟩, step204124⟩, True.intro⟩, True.intro⟩, step204125⟩, True.intro⟩, step204126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71260 : Forces 13 101 10 [1,3,0,7,0,6,9,0,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129345
  decide +kernel

theorem step204127 : Forces 13 101 12 [1,3,0,7,0,6,0,9,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204128 : Forces 13 101 12 [1,3,11,7,0,6,0,9,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294944 : Forces 13 101 13 [1,3,0,7,11,6,0,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294945 : Forces 13 101 13 [1,3,12,7,11,6,0,9,5,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step294946 : Forces 13 101 13 [1,3,0,7,11,6,12,9,5,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step294947 : Forces 13 101 13 [1,3,0,7,11,6,0,9,5,12,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204129 : Forces 13 101 12 [1,3,0,7,11,6,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294946⟩, True.intro⟩, True.intro⟩, step294947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294948 : Forces 13 101 13 [1,3,0,7,0,6,11,9,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372805 : Forces 13 101 14 [1,3,12,7,0,6,11,9,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step372806 : Forces 13 101 14 [1,3,12,7,13,6,11,9,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step372807 : Forces 13 101 14 [1,3,12,7,0,6,11,9,5,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step294949 : Forces 13 101 13 [1,3,12,7,0,6,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step372805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294950 : Forces 13 101 13 [1,3,0,7,12,6,11,9,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step294951 : Forces 13 101 13 [1,3,0,7,0,6,11,9,5,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step204130 : Forces 13 101 12 [1,3,0,7,0,6,11,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step294948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294949⟩, True.intro⟩, step294950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294952 : Forces 13 101 13 [1,3,0,7,0,6,0,9,5,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step294953 : Forces 13 101 13 [1,3,12,7,0,6,0,9,5,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step294954 : Forces 13 101 13 [1,3,0,7,12,6,0,9,5,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294955 : Forces 13 101 13 [1,3,0,7,0,6,12,9,5,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204131 : Forces 13 101 12 [1,3,0,7,0,6,0,9,5,11,8,2] [] Required := by
  refine splitGap ?_ step294952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294953⟩, True.intro⟩, step294954⟩, True.intro⟩, step294955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129346 : Forces 13 101 11 [1,3,0,7,0,6,0,9,5,0,8,2] [] Required := by
  refine splitGap ?_ step204127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204128⟩, True.intro⟩, step204129⟩, True.intro⟩, step204130⟩, True.intro⟩, True.intro⟩, step204131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71261 : Forces 13 101 10 [1,3,0,7,0,6,0,9,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129346
  decide +kernel

theorem step204132 : Forces 13 101 12 [1,3,0,7,0,6,0,0,5,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204133 : Forces 13 101 12 [1,3,11,7,0,6,0,0,5,9,8,2] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step204134 : Forces 13 101 12 [1,3,0,7,11,6,0,0,5,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step204135 : Forces 13 101 12 [1,3,0,7,0,6,11,0,5,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step204136 : Forces 13 101 12 [1,3,0,7,0,6,0,11,5,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129347 : Forces 13 101 11 [1,3,0,7,0,6,0,0,5,9,8,2] [] Required := by
  refine splitGap ?_ step204132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204133⟩, True.intro⟩, step204134⟩, True.intro⟩, step204135⟩, step204136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71262 : Forces 13 101 10 [1,3,0,7,0,6,0,0,5,9,8,2] [] Required := by
  refine advance 10 12 ?_ step129347
  decide +kernel

theorem step33187 : Forces 13 101 9 [1,3,0,7,0,6,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step71257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71258⟩, True.intro⟩, step71259⟩, True.intro⟩, step71260⟩, step71261⟩, True.intro⟩, step71262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14661 : Forces 13 101 8 [1,3,0,7,0,6,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step33181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33182⟩, True.intro⟩, step33183⟩, True.intro⟩, step33184⟩, step33185⟩, True.intro⟩, step33186⟩, step33187⟩, True.intro⟩
  decide +kernel

end Pure13L101
