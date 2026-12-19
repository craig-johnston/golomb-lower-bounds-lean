import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32372 : Forces 13 101 9 [1,3,7,0,0,5,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step32373 : Forces 13 101 9 [1,3,7,8,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step32374 : Forces 13 101 9 [1,3,7,0,8,5,0,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478c41862083102),(715,p 0xcaa529244739c2108),(714,p 0x19294a2239ce),(714,p 0x64a52839ce)] ?_
  decide +kernel

theorem step69046 : Forces 13 101 10 [1,3,7,0,0,5,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step69047 : Forces 13 101 10 [1,3,7,9,0,5,8,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6593149264a0e21061e3148),(1,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step69048 : Forces 13 101 10 [1,3,7,0,9,5,8,0,6,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a495290712830941478e41862083102),(1429,p 0x1954a5244210),(1428,p 0x64a5284210)] ?_
  decide +kernel

theorem step69049 : Forces 13 101 10 [1,3,7,0,0,5,8,9,6,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step69050 : Forces 13 101 10 [1,3,7,0,0,5,8,0,6,9,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d431692a4a0e25061e68a41842082102),(1,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step69051 : Forces 13 101 10 [1,3,7,0,0,5,8,0,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32375 : Forces 13 101 9 [1,3,7,0,0,5,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69047⟩, step69048⟩, True.intro⟩, True.intro⟩, step69049⟩, True.intro⟩, step69050⟩, step69051⟩, True.intro⟩
  decide +kernel

theorem step69052 : Forces 13 101 10 [1,3,7,0,0,5,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step69053 : Forces 13 101 10 [1,3,7,9,0,5,0,8,6,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step69054 : Forces 13 101 10 [1,3,7,0,9,5,0,8,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step69055 : Forces 13 101 10 [1,3,7,0,0,5,9,8,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step69056 : Forces 13 101 10 [1,3,7,0,0,5,0,8,6,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41852082902),(1,p 0xc98b51120e61a48841842082102),(2,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step69057 : Forces 13 101 10 [1,3,7,0,0,5,0,8,6,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32376 : Forces 13 101 9 [1,3,7,0,0,5,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step69052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69053⟩, step69054⟩, True.intro⟩, step69055⟩, True.intro⟩, True.intro⟩, step69056⟩, step69057⟩, True.intro⟩
  decide +kernel

theorem step69058 : Forces 13 101 10 [1,3,7,0,0,5,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step69059 : Forces 13 101 10 [1,3,7,9,0,5,0,0,6,8,0,2] [] Required := by
  refine priced 50 [(1,p 0x3262d431692aa9473131ca40e51872883942),(11,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step69060 : Forces 13 101 10 [1,3,7,0,9,5,0,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69061 : Forces 13 101 10 [1,3,7,0,0,5,9,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69062 : Forces 13 101 10 [1,3,7,0,0,5,0,9,6,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69063 : Forces 13 101 10 [1,3,7,0,0,5,0,0,6,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32377 : Forces 13 101 9 [1,3,7,0,0,5,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step69058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69059⟩, step69060⟩, True.intro⟩, step69061⟩, step69062⟩, True.intro⟩, True.intro⟩, step69063⟩, True.intro⟩
  decide +kernel

theorem step32378 : Forces 13 101 9 [1,3,7,0,0,5,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14484 : Forces 13 101 8 [1,3,7,0,0,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32373⟩, step32374⟩, True.intro⟩, step32375⟩, step32376⟩, True.intro⟩, step32377⟩, step32378⟩, True.intro⟩
  decide +kernel

theorem step32379 : Forces 13 101 9 [1,3,0,7,0,5,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32380 : Forces 13 101 9 [1,3,8,7,0,5,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step69064 : Forces 13 101 10 [1,3,0,7,8,5,0,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step69065 : Forces 13 101 10 [1,3,9,7,8,5,0,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step125914 : Forces 13 101 11 [1,3,0,7,8,5,9,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step125915 : Forces 13 101 11 [1,3,10,7,8,5,9,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step125916 : Forces 13 101 11 [1,3,0,7,8,5,9,10,6,0,0,2] [] Required := by
  refine priced 10002 [(441,p 0x1964c524629034618820c2),(147,p 0x1964c524629024418820c2),(687,p 0xcb2629224418820c2),(49,p 0xcb262921c318818c2),(147,p 0xcaa52921c318818c2)] ?_
  decide +kernel

theorem step125917 : Forces 13 101 11 [1,3,0,7,8,5,9,0,6,10,0,2] [] Required := by
  refine priced 10000 [(556,p 0x19316a18b499290714830941442083c618830c2),(277,p 0xc98b50c5a4a928389418420a34518828c2),(3889,p 0x5ad6)] ?_
  decide +kernel

theorem step199870 : Forces 13 101 12 [1,3,0,7,8,5,9,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step199871 : Forces 13 101 12 [1,3,11,7,8,5,9,0,6,0,10,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step199872 : Forces 13 101 12 [1,3,0,7,8,5,9,11,6,0,10,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step199873 : Forces 13 101 12 [1,3,0,7,8,5,9,0,6,11,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step125918 : Forces 13 101 11 [1,3,0,7,8,5,9,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step199870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199872⟩, True.intro⟩, step199873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69066 : Forces 13 101 10 [1,3,0,7,8,5,9,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step125914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125916⟩, True.intro⟩, step125917⟩, step125918⟩, True.intro⟩
  decide +kernel

theorem step69067 : Forces 13 101 10 [1,3,0,7,8,5,0,9,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step69068 : Forces 13 101 10 [1,3,0,7,8,5,0,0,6,9,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step125919 : Forces 13 101 11 [1,3,0,7,8,5,0,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step125920 : Forces 13 101 11 [1,3,10,7,8,5,0,0,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125921 : Forces 13 101 11 [1,3,0,7,8,5,10,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step125922 : Forces 13 101 11 [1,3,0,7,8,5,0,10,6,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step290055 : Forces 13 101 13 [1,3,0,7,8,5,0,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step290056 : Forces 13 101 13 [1,3,12,7,8,5,0,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step290057 : Forces 13 101 13 [1,3,0,7,8,5,12,0,6,10,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step414372 : Forces 13 101 15 [1,3,0,7,8,5,0,12,6,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step414373 : Forces 13 101 15 [1,3,14,7,8,5,0,12,6,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step414374 : Forces 13 101 15 [1,3,0,7,8,5,14,12,6,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step369442 : Forces 13 101 14 [1,3,0,7,8,5,0,12,6,10,9,2] [] Required := by
  refine splitGap ?_ step414372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290058 : Forces 13 101 13 [1,3,0,7,8,5,0,12,6,10,9,2] [] Required := by
  refine advance 4 6 ?_ step369442
  decide +kernel

theorem step199874 : Forces 13 101 12 [1,3,0,7,8,5,0,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step290055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290057⟩, step290058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125923 : Forces 13 101 11 [1,3,0,7,8,5,0,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199874
  decide +kernel

theorem step69069 : Forces 13 101 10 [1,3,0,7,8,5,0,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step125919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125921⟩, step125922⟩, True.intro⟩, step125923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32381 : Forces 13 101 9 [1,3,0,7,8,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69066⟩, step69067⟩, True.intro⟩, step69068⟩, step69069⟩, True.intro⟩
  decide +kernel

theorem step69070 : Forces 13 101 10 [1,3,0,7,0,5,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step69071 : Forces 13 101 10 [1,3,9,7,0,5,8,0,6,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step125924 : Forces 13 101 11 [1,3,0,7,9,5,8,0,6,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step125925 : Forces 13 101 11 [1,3,10,7,9,5,8,0,6,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step125926 : Forces 13 101 11 [1,3,0,7,9,5,8,10,6,0,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step125927 : Forces 13 101 11 [1,3,0,7,9,5,8,0,6,10,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step199875 : Forces 13 101 12 [1,3,0,7,9,5,8,0,6,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step199876 : Forces 13 101 12 [1,3,11,7,9,5,8,0,6,0,10,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step199877 : Forces 13 101 12 [1,3,0,7,9,5,8,11,6,0,10,2] [] Required := by
  refine priced 9996 [(556,p 0x19314918a40a51c528c34618830c2),(277,p 0x64c524629034618830c2)] ?_
  decide +kernel

theorem step199878 : Forces 13 101 12 [1,3,0,7,9,5,8,0,6,11,10,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step125928 : Forces 13 101 11 [1,3,0,7,9,5,8,0,6,0,10,2] [] Required := by
  refine splitGap ?_ step199875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199877⟩, True.intro⟩, step199878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69072 : Forces 13 101 10 [1,3,0,7,9,5,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step125924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125926⟩, True.intro⟩, step125927⟩, step125928⟩, True.intro⟩
  decide +kernel

theorem step69073 : Forces 13 101 10 [1,3,0,7,0,5,8,9,6,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step69074 : Forces 13 101 10 [1,3,0,7,0,5,8,0,6,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step125929 : Forces 13 101 11 [1,3,0,7,0,5,8,0,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step125930 : Forces 13 101 11 [1,3,10,7,0,5,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step290059 : Forces 13 101 13 [1,3,0,7,10,5,8,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290060 : Forces 13 101 13 [1,3,12,7,10,5,8,0,6,0,9,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step290061 : Forces 13 101 13 [1,3,0,7,10,5,8,12,6,0,9,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step290062 : Forces 13 101 13 [1,3,0,7,10,5,8,0,6,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step199879 : Forces 13 101 12 [1,3,0,7,10,5,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step290059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290061⟩, True.intro⟩, step290062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125931 : Forces 13 101 11 [1,3,0,7,10,5,8,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199879
  decide +kernel

theorem step290063 : Forces 13 101 13 [1,3,0,7,0,5,8,10,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290064 : Forces 13 101 13 [1,3,12,7,0,5,8,10,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step290065 : Forces 13 101 13 [1,3,0,7,12,5,8,10,6,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step290066 : Forces 13 101 13 [1,3,0,7,0,5,8,10,6,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step199880 : Forces 13 101 12 [1,3,0,7,0,5,8,10,6,0,9,2] [] Required := by
  refine splitGap ?_ step290063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290064⟩, True.intro⟩, step290065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125932 : Forces 13 101 11 [1,3,0,7,0,5,8,10,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199880
  decide +kernel

theorem step290067 : Forces 13 101 13 [1,3,0,7,0,5,8,0,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290068 : Forces 13 101 13 [1,3,12,7,0,5,8,0,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step290069 : Forces 13 101 13 [1,3,0,7,12,5,8,0,6,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290070 : Forces 13 101 13 [1,3,0,7,0,5,8,12,6,10,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step199881 : Forces 13 101 12 [1,3,0,7,0,5,8,0,6,10,9,2] [] Required := by
  refine splitGap ?_ step290067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290068⟩, True.intro⟩, step290069⟩, True.intro⟩, True.intro⟩, step290070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125933 : Forces 13 101 11 [1,3,0,7,0,5,8,0,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199881
  decide +kernel

theorem step69075 : Forces 13 101 10 [1,3,0,7,0,5,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step125929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125930⟩, True.intro⟩, step125931⟩, True.intro⟩, True.intro⟩, step125932⟩, True.intro⟩, step125933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32382 : Forces 13 101 9 [1,3,0,7,0,5,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step69070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69071⟩, True.intro⟩, step69072⟩, True.intro⟩, True.intro⟩, step69073⟩, True.intro⟩, step69074⟩, step69075⟩, True.intro⟩
  decide +kernel

theorem step69076 : Forces 13 101 10 [1,3,0,7,0,5,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69077 : Forces 13 101 10 [1,3,9,7,0,5,0,8,6,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step69078 : Forces 13 101 10 [1,3,0,7,9,5,0,8,6,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step69079 : Forces 13 101 10 [1,3,0,7,0,5,9,8,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step125934 : Forces 13 101 11 [1,3,0,7,0,5,0,8,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125935 : Forces 13 101 11 [1,3,10,7,0,5,0,8,6,9,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step125936 : Forces 13 101 11 [1,3,0,7,10,5,0,8,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step125937 : Forces 13 101 11 [1,3,0,7,0,5,10,8,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step199882 : Forces 13 101 12 [1,3,0,7,0,5,0,8,6,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199883 : Forces 13 101 12 [1,3,11,7,0,5,0,8,6,9,10,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step199884 : Forces 13 101 12 [1,3,0,7,11,5,0,8,6,9,10,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step199885 : Forces 13 101 12 [1,3,0,7,0,5,11,8,6,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step125938 : Forces 13 101 11 [1,3,0,7,0,5,0,8,6,9,10,2] [] Required := by
  refine splitGap ?_ step199882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199883⟩, True.intro⟩, step199884⟩, True.intro⟩, step199885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69080 : Forces 13 101 10 [1,3,0,7,0,5,0,8,6,9,0,2] [] Required := by
  refine splitGap ?_ step125934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125935⟩, True.intro⟩, step125936⟩, True.intro⟩, step125937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125938⟩, True.intro⟩
  decide +kernel

theorem step125939 : Forces 13 101 11 [1,3,0,7,0,5,0,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125940 : Forces 13 101 11 [1,3,10,7,0,5,0,8,6,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step290071 : Forces 13 101 13 [1,3,0,7,10,5,0,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290072 : Forces 13 101 13 [1,3,12,7,10,5,0,8,6,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step290073 : Forces 13 101 13 [1,3,0,7,10,5,12,8,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step369443 : Forces 13 101 14 [1,3,0,7,10,5,0,8,6,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369444 : Forces 13 101 14 [1,3,13,7,10,5,0,8,6,12,9,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step369445 : Forces 13 101 14 [1,3,0,7,10,5,13,8,6,12,9,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step290074 : Forces 13 101 13 [1,3,0,7,10,5,0,8,6,12,9,2] [] Required := by
  refine splitGap ?_ step369443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199886 : Forces 13 101 12 [1,3,0,7,10,5,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step290071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290073⟩, True.intro⟩, True.intro⟩, step290074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125941 : Forces 13 101 11 [1,3,0,7,10,5,0,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199886
  decide +kernel

theorem step290075 : Forces 13 101 13 [1,3,0,7,0,5,10,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290076 : Forces 13 101 13 [1,3,12,7,0,5,10,8,6,0,9,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step290077 : Forces 13 101 13 [1,3,0,7,12,5,10,8,6,0,9,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step290078 : Forces 13 101 13 [1,3,0,7,0,5,10,8,6,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step199887 : Forces 13 101 12 [1,3,0,7,0,5,10,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step290075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290076⟩, True.intro⟩, step290077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125942 : Forces 13 101 11 [1,3,0,7,0,5,10,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199887
  decide +kernel

theorem step290079 : Forces 13 101 13 [1,3,0,7,0,5,0,8,6,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290080 : Forces 13 101 13 [1,3,12,7,0,5,0,8,6,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step290081 : Forces 13 101 13 [1,3,0,7,12,5,0,8,6,10,9,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290082 : Forces 13 101 13 [1,3,0,7,0,5,12,8,6,10,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step199888 : Forces 13 101 12 [1,3,0,7,0,5,0,8,6,10,9,2] [] Required := by
  refine splitGap ?_ step290079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290080⟩, True.intro⟩, step290081⟩, True.intro⟩, step290082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125943 : Forces 13 101 11 [1,3,0,7,0,5,0,8,6,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199888
  decide +kernel

theorem step69081 : Forces 13 101 10 [1,3,0,7,0,5,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step125939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125940⟩, True.intro⟩, step125941⟩, True.intro⟩, step125942⟩, True.intro⟩, True.intro⟩, step125943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32383 : Forces 13 101 9 [1,3,0,7,0,5,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step69076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69077⟩, True.intro⟩, step69078⟩, True.intro⟩, step69079⟩, True.intro⟩, True.intro⟩, step69080⟩, step69081⟩, True.intro⟩
  decide +kernel

theorem step69082 : Forces 13 101 10 [1,3,0,7,0,5,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69083 : Forces 13 101 10 [1,3,9,7,0,5,0,0,6,8,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step69084 : Forces 13 101 10 [1,3,0,7,9,5,0,0,6,8,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69085 : Forces 13 101 10 [1,3,0,7,0,5,9,0,6,8,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step125944 : Forces 13 101 11 [1,3,0,7,0,5,0,9,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125945 : Forces 13 101 11 [1,3,10,7,0,5,0,9,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step125946 : Forces 13 101 11 [1,3,0,7,10,5,0,9,6,8,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step125947 : Forces 13 101 11 [1,3,0,7,0,5,10,9,6,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step125948 : Forces 13 101 11 [1,3,0,7,0,5,0,9,6,8,10,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step69086 : Forces 13 101 10 [1,3,0,7,0,5,0,9,6,8,0,2] [] Required := by
  refine splitGap ?_ step125944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125945⟩, True.intro⟩, step125946⟩, True.intro⟩, step125947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125948⟩, True.intro⟩
  decide +kernel

theorem step125949 : Forces 13 101 11 [1,3,0,7,0,5,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125950 : Forces 13 101 11 [1,3,10,7,0,5,0,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step125951 : Forces 13 101 11 [1,3,0,7,10,5,0,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step290083 : Forces 13 101 13 [1,3,0,7,0,5,10,0,6,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290084 : Forces 13 101 13 [1,3,12,7,0,5,10,0,6,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step290085 : Forces 13 101 13 [1,3,0,7,12,5,10,0,6,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step290086 : Forces 13 101 13 [1,3,0,7,0,5,10,12,6,8,9,2] [] Required := by
  refine priced 10 [(1,p 0x1e314824418820c2),(1,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step199889 : Forces 13 101 12 [1,3,0,7,0,5,10,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step290083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290084⟩, True.intro⟩, step290085⟩, True.intro⟩, True.intro⟩, step290086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125952 : Forces 13 101 11 [1,3,0,7,0,5,10,0,6,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199889
  decide +kernel

theorem step125953 : Forces 13 101 11 [1,3,0,7,0,5,0,10,6,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step69087 : Forces 13 101 10 [1,3,0,7,0,5,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step125949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125950⟩, True.intro⟩, step125951⟩, True.intro⟩, step125952⟩, step125953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32384 : Forces 13 101 9 [1,3,0,7,0,5,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step69082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69083⟩, True.intro⟩, step69084⟩, True.intro⟩, step69085⟩, step69086⟩, True.intro⟩, True.intro⟩, step69087⟩, True.intro⟩
  decide +kernel

theorem step69088 : Forces 13 101 10 [1,3,0,7,0,5,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69089 : Forces 13 101 10 [1,3,9,7,0,5,0,0,6,0,8,2] [] Required := by
  refine priced 9 [(2,p 0x3252924d11ce61a2948),(1,p 0x52944cf1ce61a2948),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step199890 : Forces 13 101 12 [1,3,0,7,9,5,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step199891 : Forces 13 101 12 [1,3,11,7,9,5,0,0,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199892 : Forces 13 101 12 [1,3,0,7,9,5,11,0,6,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step290087 : Forces 13 101 13 [1,3,0,7,9,5,0,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290088 : Forces 13 101 13 [1,3,12,7,9,5,0,11,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step290089 : Forces 13 101 13 [1,3,0,7,9,5,12,11,6,0,8,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step369446 : Forces 13 101 14 [1,3,0,7,9,5,0,11,6,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369447 : Forces 13 101 14 [1,3,13,7,9,5,0,11,6,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step369448 : Forces 13 101 14 [1,3,0,7,9,5,13,11,6,12,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step290090 : Forces 13 101 13 [1,3,0,7,9,5,0,11,6,12,8,2] [] Required := by
  refine splitGap ?_ step369446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199893 : Forces 13 101 12 [1,3,0,7,9,5,0,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step290087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290089⟩, True.intro⟩, True.intro⟩, step290090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199894 : Forces 13 101 12 [1,3,0,7,9,5,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step125954 : Forces 13 101 11 [1,3,0,7,9,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step199890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199892⟩, step199893⟩, True.intro⟩, step199894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69090 : Forces 13 101 10 [1,3,0,7,9,5,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125954
  decide +kernel

theorem step199895 : Forces 13 101 12 [1,3,0,7,0,5,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step199896 : Forces 13 101 12 [1,3,11,7,0,5,9,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step290091 : Forces 13 101 13 [1,3,0,7,11,5,9,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step290092 : Forces 13 101 13 [1,3,12,7,11,5,9,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step290093 : Forces 13 101 13 [1,3,0,7,11,5,9,12,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step290094 : Forces 13 101 13 [1,3,0,7,11,5,9,0,6,12,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step199897 : Forces 13 101 12 [1,3,0,7,11,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step290091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290093⟩, True.intro⟩, step290094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290095 : Forces 13 101 13 [1,3,0,7,0,5,9,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step369449 : Forces 13 101 14 [1,3,12,7,0,5,9,11,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step369450 : Forces 13 101 14 [1,3,12,7,13,5,9,11,6,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step369451 : Forces 13 101 14 [1,3,12,7,0,5,9,11,6,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step290096 : Forces 13 101 13 [1,3,12,7,0,5,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step369449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290097 : Forces 13 101 13 [1,3,0,7,12,5,9,11,6,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step290098 : Forces 13 101 13 [1,3,0,7,0,5,9,11,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step199898 : Forces 13 101 12 [1,3,0,7,0,5,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step290095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290096⟩, True.intro⟩, step290097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290099 : Forces 13 101 13 [1,3,0,7,0,5,9,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290100 : Forces 13 101 13 [1,3,12,7,0,5,9,0,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step290101 : Forces 13 101 13 [1,3,0,7,12,5,9,0,6,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290102 : Forces 13 101 13 [1,3,0,7,0,5,9,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199899 : Forces 13 101 12 [1,3,0,7,0,5,9,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step290099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290100⟩, True.intro⟩, step290101⟩, True.intro⟩, True.intro⟩, step290102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125955 : Forces 13 101 11 [1,3,0,7,0,5,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step199895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199896⟩, True.intro⟩, step199897⟩, True.intro⟩, True.intro⟩, step199898⟩, True.intro⟩, step199899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69091 : Forces 13 101 10 [1,3,0,7,0,5,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125955
  decide +kernel

theorem step199900 : Forces 13 101 12 [1,3,0,7,0,5,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199901 : Forces 13 101 12 [1,3,11,7,0,5,0,9,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step290103 : Forces 13 101 13 [1,3,0,7,11,5,0,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step290104 : Forces 13 101 13 [1,3,12,7,11,5,0,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step290105 : Forces 13 101 13 [1,3,0,7,11,5,12,9,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step290106 : Forces 13 101 13 [1,3,0,7,11,5,0,9,6,12,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step199902 : Forces 13 101 12 [1,3,0,7,11,5,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step290103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290105⟩, True.intro⟩, True.intro⟩, step290106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290107 : Forces 13 101 13 [1,3,0,7,0,5,11,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step290108 : Forces 13 101 13 [1,3,12,7,0,5,11,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step369452 : Forces 13 101 14 [1,3,0,7,12,5,11,9,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step369453 : Forces 13 101 14 [1,3,13,7,12,5,11,9,6,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step369454 : Forces 13 101 14 [1,3,0,7,12,5,11,9,6,13,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step290109 : Forces 13 101 13 [1,3,0,7,12,5,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step369452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290110 : Forces 13 101 13 [1,3,0,7,0,5,11,9,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step199903 : Forces 13 101 12 [1,3,0,7,0,5,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step290107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290108⟩, True.intro⟩, step290109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290111 : Forces 13 101 13 [1,3,0,7,0,5,0,9,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290112 : Forces 13 101 13 [1,3,12,7,0,5,0,9,6,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step290113 : Forces 13 101 13 [1,3,0,7,12,5,0,9,6,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step290114 : Forces 13 101 13 [1,3,0,7,0,5,12,9,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step199904 : Forces 13 101 12 [1,3,0,7,0,5,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step290111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290112⟩, True.intro⟩, step290113⟩, True.intro⟩, step290114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125956 : Forces 13 101 11 [1,3,0,7,0,5,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step199900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199901⟩, True.intro⟩, step199902⟩, True.intro⟩, step199903⟩, True.intro⟩, True.intro⟩, step199904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69092 : Forces 13 101 10 [1,3,0,7,0,5,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125956
  decide +kernel

theorem step199905 : Forces 13 101 12 [1,3,0,7,0,5,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199906 : Forces 13 101 12 [1,3,11,7,0,5,0,0,6,9,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step199907 : Forces 13 101 12 [1,3,0,7,11,5,0,0,6,9,8,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step290115 : Forces 13 101 13 [1,3,0,7,0,5,11,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290116 : Forces 13 101 13 [1,3,12,7,0,5,11,0,6,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step290117 : Forces 13 101 13 [1,3,0,7,12,5,11,0,6,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step290118 : Forces 13 101 13 [1,3,0,7,0,5,11,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step199908 : Forces 13 101 12 [1,3,0,7,0,5,11,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step290115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290116⟩, True.intro⟩, step290117⟩, True.intro⟩, True.intro⟩, step290118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199909 : Forces 13 101 12 [1,3,0,7,0,5,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125957 : Forces 13 101 11 [1,3,0,7,0,5,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step199905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199906⟩, True.intro⟩, step199907⟩, True.intro⟩, step199908⟩, step199909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69093 : Forces 13 101 10 [1,3,0,7,0,5,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125957
  decide +kernel

theorem step32385 : Forces 13 101 9 [1,3,0,7,0,5,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step69088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69089⟩, True.intro⟩, step69090⟩, True.intro⟩, step69091⟩, step69092⟩, True.intro⟩, step69093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14485 : Forces 13 101 8 [1,3,0,7,0,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step32379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32380⟩, True.intro⟩, step32381⟩, True.intro⟩, step32382⟩, step32383⟩, True.intro⟩, step32384⟩, step32385⟩, True.intro⟩
  decide +kernel

end Pure13L101
