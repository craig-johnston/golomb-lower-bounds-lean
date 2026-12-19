import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32204 : Forces 13 101 9 [1,3,0,6,7,5,0,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb2992730839439c82c518828c2),(1,p 0x6596534c839839ca24418820c2),(1,p 0x32ca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step32205 : Forces 13 101 9 [1,3,8,6,7,5,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step32206 : Forces 13 101 9 [1,3,0,6,7,5,8,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step32207 : Forces 13 101 9 [1,3,0,6,7,5,0,8,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step32208 : Forces 13 101 9 [1,3,0,6,7,5,0,0,8,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step68563 : Forces 13 101 10 [1,3,0,6,7,5,0,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step68564 : Forces 13 101 10 [1,3,9,6,7,5,0,0,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step68565 : Forces 13 101 10 [1,3,0,6,7,5,9,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step68566 : Forces 13 101 10 [1,3,0,6,7,5,0,9,0,8,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step68567 : Forces 13 101 10 [1,3,0,6,7,5,0,0,9,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d4316932a92730839441c834618830c2),(834,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125268 : Forces 13 101 11 [1,3,0,6,7,5,0,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step125269 : Forces 13 101 11 [1,3,10,6,7,5,0,0,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step125270 : Forces 13 101 11 [1,3,0,6,7,5,10,0,0,8,9,2] [] Required := by
  refine priced 10 [(1,p 0x329928388418420a34518828c2),(4,p 0x264210)] ?_
  decide +kernel

theorem step125271 : Forces 13 101 11 [1,3,0,6,7,5,0,10,0,8,9,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a90730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step125272 : Forces 13 101 11 [1,3,0,6,7,5,0,0,10,8,9,2] [] Required := by
  refine collision 3 6 8 10 18 ?_
  decide +kernel

theorem step68568 : Forces 13 101 10 [1,3,0,6,7,5,0,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step125268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125270⟩, step125271⟩, step125272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32209 : Forces 13 101 9 [1,3,0,6,7,5,0,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step68563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68565⟩, step68566⟩, step68567⟩, True.intro⟩, step68568⟩, True.intro⟩
  decide +kernel

theorem step32210 : Forces 13 101 9 [1,3,0,6,7,5,0,0,0,0,8,2] [] Required := by
  refine priced 9999 [(417,p 0x32cb2992730839439c834618830c2),(416,p 0x32caa990730839439c834618830c2),(2917,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step14453 : Forces 13 101 8 [1,3,0,6,7,5,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32206⟩, step32207⟩, step32208⟩, step32209⟩, step32210⟩, True.intro⟩
  decide +kernel

theorem step32211 : Forces 13 101 9 [1,3,0,6,0,5,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step32212 : Forces 13 101 9 [1,3,8,6,0,5,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step32213 : Forces 13 101 9 [1,3,0,6,8,5,7,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step68569 : Forces 13 101 10 [1,3,0,6,0,5,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step68570 : Forces 13 101 10 [1,3,9,6,0,5,7,8,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step68571 : Forces 13 101 10 [1,3,0,6,9,5,7,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step68572 : Forces 13 101 10 [1,3,0,6,0,5,7,8,9,0,0,2] [] Required := by
  refine priced 10004 [(108,p 0x32c98a48c520628e2d462649483c718838c2),(967,p 0xcb2629229481e394824418820c2),(430,p 0x65929491e314824418820c2)] ?_
  decide +kernel

theorem step125273 : Forces 13 101 11 [1,3,0,6,0,5,7,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125274 : Forces 13 101 11 [1,3,10,6,0,5,7,8,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step125275 : Forces 13 101 11 [1,3,0,6,10,5,7,8,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125276 : Forces 13 101 11 [1,3,0,6,0,5,7,8,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step125277 : Forces 13 101 11 [1,3,0,6,0,5,7,8,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68573 : Forces 13 101 10 [1,3,0,6,0,5,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step125273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125274⟩, True.intro⟩, step125275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125276⟩, True.intro⟩, step125277⟩, True.intro⟩
  decide +kernel

theorem step125278 : Forces 13 101 11 [1,3,0,6,0,5,7,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step125279 : Forces 13 101 11 [1,3,10,6,0,5,7,8,0,0,9,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step125280 : Forces 13 101 11 [1,3,0,6,10,5,7,8,0,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step368879 : Forces 13 101 14 [1,3,0,6,0,5,7,8,10,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step368880 : Forces 13 101 14 [1,3,13,6,0,5,7,8,10,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x1929491e2948)] ?_
  decide +kernel

theorem step368881 : Forces 13 101 14 [1,3,0,6,13,5,7,8,10,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step368882 : Forces 13 101 14 [1,3,0,6,0,5,7,8,10,13,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step289264 : Forces 13 101 13 [1,3,0,6,0,5,7,8,10,0,9,2] [] Required := by
  refine splitGap ?_ step368879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368880⟩, True.intro⟩, step368881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199406 : Forces 13 101 12 [1,3,0,6,0,5,7,8,10,0,9,2] [] Required := by
  refine advance 5 7 ?_ step289264
  decide +kernel

theorem step125281 : Forces 13 101 11 [1,3,0,6,0,5,7,8,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199406
  decide +kernel

theorem step368883 : Forces 13 101 14 [1,3,0,6,0,5,7,8,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step368884 : Forces 13 101 14 [1,3,13,6,0,5,7,8,0,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368885 : Forces 13 101 14 [1,3,0,6,13,5,7,8,0,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step368886 : Forces 13 101 14 [1,3,0,6,0,5,7,8,13,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step289265 : Forces 13 101 13 [1,3,0,6,0,5,7,8,0,10,9,2] [] Required := by
  refine splitGap ?_ step368883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368884⟩, True.intro⟩, step368885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199407 : Forces 13 101 12 [1,3,0,6,0,5,7,8,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step289265
  decide +kernel

theorem step125282 : Forces 13 101 11 [1,3,0,6,0,5,7,8,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199407
  decide +kernel

theorem step68574 : Forces 13 101 10 [1,3,0,6,0,5,7,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step125278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125279⟩, True.intro⟩, step125280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125281⟩, step125282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32214 : Forces 13 101 9 [1,3,0,6,0,5,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step68569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68570⟩, True.intro⟩, step68571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68572⟩, step68573⟩, step68574⟩, True.intro⟩
  decide +kernel

theorem step68575 : Forces 13 101 10 [1,3,0,6,0,5,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step68576 : Forces 13 101 10 [1,3,9,6,0,5,7,0,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step68577 : Forces 13 101 10 [1,3,0,6,9,5,7,0,8,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x2e5294)] ?_
  decide +kernel

theorem step68578 : Forces 13 101 10 [1,3,0,6,0,5,7,9,8,0,0,2] [] Required := by
  refine priced 10004 [(108,p 0x32c98a48c520628e2d462649483c718838c2),(967,p 0xcb2629229481e394824418820c2),(430,p 0x65929491e314824418820c2)] ?_
  decide +kernel

theorem step68579 : Forces 13 101 10 [1,3,0,6,0,5,7,0,8,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125283 : Forces 13 101 11 [1,3,0,6,0,5,7,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step125284 : Forces 13 101 11 [1,3,10,6,0,5,7,0,8,0,9,2] [] Required := by
  refine priced 2 [(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step368887 : Forces 13 101 14 [1,3,0,6,10,5,7,0,8,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368888 : Forces 13 101 14 [1,3,13,6,10,5,7,0,8,0,9,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step368889 : Forces 13 101 14 [1,3,0,6,10,5,7,13,8,0,9,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step368890 : Forces 13 101 14 [1,3,0,6,10,5,7,0,8,13,9,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step289266 : Forces 13 101 13 [1,3,0,6,10,5,7,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step368887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368889⟩, True.intro⟩, step368890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199408 : Forces 13 101 12 [1,3,0,6,10,5,7,0,8,0,9,2] [] Required := by
  refine advance 5 7 ?_ step289266
  decide +kernel

theorem step125285 : Forces 13 101 11 [1,3,0,6,10,5,7,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199408
  decide +kernel

theorem step368891 : Forces 13 101 14 [1,3,0,6,0,5,7,10,8,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step368892 : Forces 13 101 14 [1,3,13,6,0,5,7,10,8,0,9,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step368893 : Forces 13 101 14 [1,3,0,6,13,5,7,10,8,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step368894 : Forces 13 101 14 [1,3,0,6,0,5,7,10,8,13,9,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step289267 : Forces 13 101 13 [1,3,0,6,0,5,7,10,8,0,9,2] [] Required := by
  refine splitGap ?_ step368891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368892⟩, True.intro⟩, step368893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199409 : Forces 13 101 12 [1,3,0,6,0,5,7,10,8,0,9,2] [] Required := by
  refine advance 5 7 ?_ step289267
  decide +kernel

theorem step125286 : Forces 13 101 11 [1,3,0,6,0,5,7,10,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199409
  decide +kernel

theorem step368895 : Forces 13 101 14 [1,3,0,6,0,5,7,0,8,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step368896 : Forces 13 101 14 [1,3,13,6,0,5,7,0,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368897 : Forces 13 101 14 [1,3,0,6,13,5,7,0,8,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step368898 : Forces 13 101 14 [1,3,0,6,0,5,7,13,8,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step289268 : Forces 13 101 13 [1,3,0,6,0,5,7,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step368895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368896⟩, True.intro⟩, step368897⟩, True.intro⟩, True.intro⟩, step368898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199410 : Forces 13 101 12 [1,3,0,6,0,5,7,0,8,10,9,2] [] Required := by
  refine advance 5 7 ?_ step289268
  decide +kernel

theorem step125287 : Forces 13 101 11 [1,3,0,6,0,5,7,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199410
  decide +kernel

theorem step68580 : Forces 13 101 10 [1,3,0,6,0,5,7,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step125283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125284⟩, True.intro⟩, step125285⟩, True.intro⟩, True.intro⟩, step125286⟩, True.intro⟩, step125287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32215 : Forces 13 101 9 [1,3,0,6,0,5,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step68575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68576⟩, True.intro⟩, step68577⟩, True.intro⟩, True.intro⟩, step68578⟩, True.intro⟩, step68579⟩, step68580⟩, True.intro⟩
  decide +kernel

theorem step68581 : Forces 13 101 10 [1,3,0,6,0,5,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step68582 : Forces 13 101 10 [1,3,9,6,0,5,7,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step125288 : Forces 13 101 11 [1,3,0,6,9,5,7,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step125289 : Forces 13 101 11 [1,3,10,6,9,5,7,0,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step125290 : Forces 13 101 11 [1,3,0,6,9,5,7,10,0,8,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step199411 : Forces 13 101 12 [1,3,0,6,9,5,7,0,10,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step199412 : Forces 13 101 12 [1,3,11,6,9,5,7,0,10,8,0,2] [] Required := by
  refine collision 0 4 4 7 21 ?_
  decide +kernel

theorem step199413 : Forces 13 101 12 [1,3,0,6,9,5,7,11,10,8,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199414 : Forces 13 101 12 [1,3,0,6,9,5,7,0,10,8,11,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step125291 : Forces 13 101 11 [1,3,0,6,9,5,7,0,10,8,0,2] [] Required := by
  refine splitGap ?_ step199411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199413⟩, True.intro⟩, True.intro⟩, step199414⟩, True.intro⟩
  decide +kernel

theorem step125292 : Forces 13 101 11 [1,3,0,6,9,5,7,0,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68583 : Forces 13 101 10 [1,3,0,6,9,5,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step125288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125290⟩, step125291⟩, True.intro⟩, step125292⟩, True.intro⟩
  decide +kernel

theorem step125293 : Forces 13 101 11 [1,3,0,6,0,5,7,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125294 : Forces 13 101 11 [1,3,10,6,0,5,7,9,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step125295 : Forces 13 101 11 [1,3,0,6,10,5,7,9,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step125296 : Forces 13 101 11 [1,3,0,6,0,5,7,9,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step125297 : Forces 13 101 11 [1,3,0,6,0,5,7,9,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step68584 : Forces 13 101 10 [1,3,0,6,0,5,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step125293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125294⟩, True.intro⟩, step125295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125296⟩, True.intro⟩, step125297⟩, True.intro⟩
  decide +kernel

theorem step68585 : Forces 13 101 10 [1,3,0,6,0,5,7,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125298 : Forces 13 101 11 [1,3,0,6,0,5,7,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step125299 : Forces 13 101 11 [1,3,10,6,0,5,7,0,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step368899 : Forces 13 101 14 [1,3,0,6,10,5,7,0,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step368900 : Forces 13 101 14 [1,3,13,6,10,5,7,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step414083 : Forces 13 101 15 [1,3,0,6,10,5,7,13,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414084 : Forces 13 101 15 [1,3,14,6,10,5,7,13,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414085 : Forces 13 101 15 [1,3,0,6,10,5,7,13,14,8,9,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step368901 : Forces 13 101 14 [1,3,0,6,10,5,7,13,0,8,9,2] [] Required := by
  refine splitGap ?_ step414083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368902 : Forces 13 101 14 [1,3,0,6,10,5,7,0,13,8,9,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step289269 : Forces 13 101 13 [1,3,0,6,10,5,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step368899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368901⟩, step368902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199415 : Forces 13 101 12 [1,3,0,6,10,5,7,0,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step289269
  decide +kernel

theorem step125300 : Forces 13 101 11 [1,3,0,6,10,5,7,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199415
  decide +kernel

theorem step125301 : Forces 13 101 11 [1,3,0,6,0,5,7,10,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step368903 : Forces 13 101 14 [1,3,0,6,0,5,7,0,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step368904 : Forces 13 101 14 [1,3,13,6,0,5,7,0,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step368905 : Forces 13 101 14 [1,3,0,6,13,5,7,0,10,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step368906 : Forces 13 101 14 [1,3,0,6,0,5,7,13,10,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step289270 : Forces 13 101 13 [1,3,0,6,0,5,7,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step368903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368904⟩, True.intro⟩, step368905⟩, True.intro⟩, True.intro⟩, step368906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199416 : Forces 13 101 12 [1,3,0,6,0,5,7,0,10,8,9,2] [] Required := by
  refine advance 5 7 ?_ step289270
  decide +kernel

theorem step125302 : Forces 13 101 11 [1,3,0,6,0,5,7,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199416
  decide +kernel

theorem step68586 : Forces 13 101 10 [1,3,0,6,0,5,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step125298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125299⟩, True.intro⟩, step125300⟩, True.intro⟩, True.intro⟩, step125301⟩, step125302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32216 : Forces 13 101 9 [1,3,0,6,0,5,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step68581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68582⟩, True.intro⟩, step68583⟩, True.intro⟩, True.intro⟩, step68584⟩, step68585⟩, True.intro⟩, step68586⟩, True.intro⟩
  decide +kernel

theorem step68587 : Forces 13 101 10 [1,3,0,6,0,5,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step68588 : Forces 13 101 10 [1,3,9,6,0,5,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step68589 : Forces 13 101 10 [1,3,0,6,9,5,7,0,0,0,8,2] [] Required := by
  refine priced 10002 [(526,p 0x196552507128308414420834618830c2),(527,p 0x6594c841c420c2c418820c2),(3158,p 0xaa64210)] ?_
  decide +kernel

theorem step199417 : Forces 13 101 12 [1,3,0,6,0,5,7,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199418 : Forces 13 101 12 [1,3,11,6,0,5,7,9,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step199419 : Forces 13 101 12 [1,3,0,6,11,5,7,9,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step368907 : Forces 13 101 14 [1,3,0,6,0,5,7,9,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step368908 : Forces 13 101 14 [1,3,13,6,0,5,7,9,11,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step414086 : Forces 13 101 15 [1,3,0,6,13,5,7,9,11,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414087 : Forces 13 101 15 [1,3,14,6,13,5,7,9,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step414088 : Forces 13 101 15 [1,3,0,6,13,5,7,9,11,14,8,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step368909 : Forces 13 101 14 [1,3,0,6,13,5,7,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step414086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368910 : Forces 13 101 14 [1,3,0,6,0,5,7,9,11,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step289271 : Forces 13 101 13 [1,3,0,6,0,5,7,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step368907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368908⟩, True.intro⟩, step368909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199420 : Forces 13 101 12 [1,3,0,6,0,5,7,9,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step289271
  decide +kernel

theorem step199421 : Forces 13 101 12 [1,3,0,6,0,5,7,9,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step125303 : Forces 13 101 11 [1,3,0,6,0,5,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step199417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199418⟩, True.intro⟩, step199419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199420⟩, step199421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68590 : Forces 13 101 10 [1,3,0,6,0,5,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125303
  decide +kernel

theorem step199422 : Forces 13 101 12 [1,3,0,6,0,5,7,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step199423 : Forces 13 101 12 [1,3,11,6,0,5,7,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step368911 : Forces 13 101 14 [1,3,0,6,11,5,7,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step368912 : Forces 13 101 14 [1,3,13,6,11,5,7,0,9,0,8,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step368913 : Forces 13 101 14 [1,3,0,6,11,5,7,13,9,0,8,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step368914 : Forces 13 101 14 [1,3,0,6,11,5,7,0,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step289272 : Forces 13 101 13 [1,3,0,6,11,5,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step368911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368913⟩, True.intro⟩, step368914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199424 : Forces 13 101 12 [1,3,0,6,11,5,7,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step289272
  decide +kernel

theorem step368915 : Forces 13 101 14 [1,3,0,6,0,5,7,11,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step368916 : Forces 13 101 14 [1,3,13,6,0,5,7,11,9,0,8,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step368917 : Forces 13 101 14 [1,3,0,6,13,5,7,11,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step368918 : Forces 13 101 14 [1,3,0,6,0,5,7,11,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step289273 : Forces 13 101 13 [1,3,0,6,0,5,7,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step368915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368916⟩, True.intro⟩, step368917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199425 : Forces 13 101 12 [1,3,0,6,0,5,7,11,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step289273
  decide +kernel

theorem step368919 : Forces 13 101 14 [1,3,0,6,0,5,7,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step368920 : Forces 13 101 14 [1,3,13,6,0,5,7,0,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368921 : Forces 13 101 14 [1,3,0,6,13,5,7,0,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step368922 : Forces 13 101 14 [1,3,0,6,0,5,7,13,9,11,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step289274 : Forces 13 101 13 [1,3,0,6,0,5,7,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step368919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368920⟩, True.intro⟩, step368921⟩, True.intro⟩, True.intro⟩, step368922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199426 : Forces 13 101 12 [1,3,0,6,0,5,7,0,9,11,8,2] [] Required := by
  refine advance 5 7 ?_ step289274
  decide +kernel

theorem step125304 : Forces 13 101 11 [1,3,0,6,0,5,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step199422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199423⟩, True.intro⟩, step199424⟩, True.intro⟩, True.intro⟩, step199425⟩, True.intro⟩, step199426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68591 : Forces 13 101 10 [1,3,0,6,0,5,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125304
  decide +kernel

theorem step199427 : Forces 13 101 12 [1,3,0,6,0,5,7,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step199428 : Forces 13 101 12 [1,3,11,6,0,5,7,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199429 : Forces 13 101 12 [1,3,0,6,11,5,7,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step368923 : Forces 13 101 14 [1,3,0,6,0,5,7,11,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step368924 : Forces 13 101 14 [1,3,13,6,0,5,7,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step368925 : Forces 13 101 14 [1,3,0,6,13,5,7,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step414089 : Forces 13 101 15 [1,3,0,6,0,5,7,11,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step414090 : Forces 13 101 15 [1,3,14,6,0,5,7,11,13,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414091 : Forces 13 101 15 [1,3,0,6,14,5,7,11,13,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step368926 : Forces 13 101 14 [1,3,0,6,0,5,7,11,13,9,8,2] [] Required := by
  refine splitGap ?_ step414089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414090⟩, True.intro⟩, step414091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289275 : Forces 13 101 13 [1,3,0,6,0,5,7,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step368923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368924⟩, True.intro⟩, step368925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199430 : Forces 13 101 12 [1,3,0,6,0,5,7,11,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step289275
  decide +kernel

theorem step368927 : Forces 13 101 14 [1,3,0,6,0,5,7,0,11,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step368928 : Forces 13 101 14 [1,3,13,6,0,5,7,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step368929 : Forces 13 101 14 [1,3,0,6,13,5,7,0,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step368930 : Forces 13 101 14 [1,3,0,6,0,5,7,13,11,9,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step289276 : Forces 13 101 13 [1,3,0,6,0,5,7,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step368927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368928⟩, True.intro⟩, step368929⟩, True.intro⟩, True.intro⟩, step368930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199431 : Forces 13 101 12 [1,3,0,6,0,5,7,0,11,9,8,2] [] Required := by
  refine advance 5 7 ?_ step289276
  decide +kernel

theorem step125305 : Forces 13 101 11 [1,3,0,6,0,5,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step199427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199428⟩, True.intro⟩, step199429⟩, True.intro⟩, True.intro⟩, step199430⟩, step199431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68592 : Forces 13 101 10 [1,3,0,6,0,5,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125305
  decide +kernel

theorem step32217 : Forces 13 101 9 [1,3,0,6,0,5,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step68587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68588⟩, True.intro⟩, step68589⟩, True.intro⟩, True.intro⟩, step68590⟩, step68591⟩, step68592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14454 : Forces 13 101 8 [1,3,0,6,0,5,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step32211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32212⟩, True.intro⟩, step32213⟩, True.intro⟩, True.intro⟩, step32214⟩, step32215⟩, step32216⟩, step32217⟩, True.intro⟩
  decide +kernel

end Pure13L101
