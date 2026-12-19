import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80276 : Forces 13 101 10 [1,5,0,8,0,4,3,0,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step80277 : Forces 13 101 10 [1,5,9,8,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb2ca64a0e21061e3148),(1,p 0xcb2aa64a0e21061e3148)] ?_
  decide +kernel

theorem step80278 : Forces 13 101 10 [1,5,0,8,9,4,3,0,0,0,0,2] [] Required := by
  refine priced 9999 [(86,p 0x659659310718830c4144a0844818840c2),(29,p 0x65965931071883094144a0844818840c2),(86,p 0x32cb2c98838c4184a0a3c718838c2),(891,p 0x196594c941c420c24418820c2),(431,p 0xcb29a6420e1c318818c2)] ?_
  decide +kernel

theorem step80279 : Forces 13 101 10 [1,5,0,8,0,4,3,9,0,0,0,2] [] Required := by
  refine priced 10003 [(286,p 0x65964a4a0524e292622394824418820c2),(1143,p 0x6595494a04a4e252622394824418820c2),(1428,p 0x195494a418c6),(857,p 0x2e5294)] ?_
  decide +kernel

theorem step80280 : Forces 13 101 10 [1,5,0,8,0,4,3,0,9,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a4a0e25061e394834418820c2),(1,p 0x65931492a4a0e25061e394824418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step140914 : Forces 13 101 11 [1,5,0,8,0,4,3,0,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step140915 : Forces 13 101 11 [1,5,10,8,0,4,3,0,0,9,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step140916 : Forces 13 101 11 [1,5,0,8,10,4,3,0,0,9,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d4659310714830941442083c718838c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step140917 : Forces 13 101 11 [1,5,0,8,0,4,3,10,0,9,0,2] [] Required := by
  refine priced 34 [(1,p 0x3262d464c4a0624e312626414844718838c2),(1,p 0x3262d464a4a0524e252622394824418820c2),(2,p 0x19316a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step140918 : Forces 13 101 11 [1,5,0,8,0,4,3,0,10,9,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step218550 : Forces 13 101 12 [1,5,0,8,0,4,3,0,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218551 : Forces 13 101 12 [1,5,11,8,0,4,3,0,0,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step218552 : Forces 13 101 12 [1,5,0,8,11,4,3,0,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step218553 : Forces 13 101 12 [1,5,0,8,0,4,3,11,0,9,10,2] [] Required := by
  refine priced 9998 [(77,p 0x64c4a0624e31262a494844718838c2),(538,p 0x64a4a0524e252622394824418820c2),(923,p 0x2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step218554 : Forces 13 101 12 [1,5,0,8,0,4,3,0,11,9,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140919 : Forces 13 101 11 [1,5,0,8,0,4,3,0,0,9,10,2] [] Required := by
  refine splitGap ?_ step218550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218551⟩, True.intro⟩, step218552⟩, True.intro⟩, True.intro⟩, step218553⟩, step218554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80281 : Forces 13 101 10 [1,5,0,8,0,4,3,0,0,9,0,2] [] Required := by
  refine splitGap ?_ step140914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140915⟩, True.intro⟩, step140916⟩, True.intro⟩, True.intro⟩, step140917⟩, step140918⟩, True.intro⟩, step140919⟩, True.intro⟩
  decide +kernel

theorem step140920 : Forces 13 101 11 [1,5,0,8,0,4,3,0,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step140921 : Forces 13 101 11 [1,5,10,8,0,4,3,0,0,0,9,2] [] Required := by
  refine priced 4 [(1,p 0x32aa6420e21061e2948)] ?_
  decide +kernel

theorem step140922 : Forces 13 101 11 [1,5,0,8,10,4,3,0,0,0,9,2] [] Required := by
  refine priced 8 [(1,p 0xcb29928388418420a34418820c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step140923 : Forces 13 101 11 [1,5,0,8,0,4,3,10,0,0,9,2] [] Required := by
  refine priced 10002 [(625,p 0x1964a4a04a4e252622394824418820c2),(208,p 0x195494a04a4e252622394824418820c2),(625,p 0x195494a04a4e25261e314824418820c2),(209,p 0xcaa4a5025271e314824418820c2),(1458,p 0x5294)] ?_
  decide +kernel

theorem step140924 : Forces 13 101 11 [1,5,0,8,0,4,3,0,10,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step311658 : Forces 13 101 13 [1,5,0,8,0,4,3,0,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311659 : Forces 13 101 13 [1,5,12,8,0,4,3,0,0,10,9,2] [] Required := by
  refine priced 4 [(1,p 0xaa6420e21061e2948)] ?_
  decide +kernel

theorem step311660 : Forces 13 101 13 [1,5,0,8,12,4,3,0,0,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311661 : Forces 13 101 13 [1,5,0,8,0,4,3,12,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step311662 : Forces 13 101 13 [1,5,0,8,0,4,3,0,12,10,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step218555 : Forces 13 101 12 [1,5,0,8,0,4,3,0,0,10,9,2] [] Required := by
  refine splitGap ?_ step311658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311659⟩, True.intro⟩, step311660⟩, True.intro⟩, True.intro⟩, step311661⟩, step311662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140925 : Forces 13 101 11 [1,5,0,8,0,4,3,0,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218555
  decide +kernel

theorem step80282 : Forces 13 101 10 [1,5,0,8,0,4,3,0,0,0,9,2] [] Required := by
  refine splitGap ?_ step140920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140921⟩, True.intro⟩, step140922⟩, True.intro⟩, True.intro⟩, step140923⟩, step140924⟩, step140925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38304 : Forces 13 101 9 [1,5,0,8,0,4,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step80276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80277⟩, True.intro⟩, step80278⟩, True.intro⟩, True.intro⟩, step80279⟩, step80280⟩, step80281⟩, step80282⟩, True.intro⟩
  decide +kernel

theorem step38305 : Forces 13 101 9 [1,5,0,0,8,4,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0xcb2cb2620e31061482913c718838c2),(185,p 0xcb2cb2520e29061282913c718838c2),(463,p 0x659551210710830d1c318818c2),(741,p 0x1955321081218c6),(926,p 0x195494a418c6)] ?_
  decide +kernel

theorem step38306 : Forces 13 101 9 [1,5,0,0,0,4,3,8,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0xcb2b94940949c4a4c44f24418820c2),(667,p 0xcb24a522c91c318818c2)] ?_
  decide +kernel

theorem step80283 : Forces 13 101 10 [1,5,0,0,0,4,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step140926 : Forces 13 101 11 [1,5,9,0,0,4,3,0,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step140927 : Forces 13 101 11 [1,5,9,10,0,4,3,0,8,0,0,2] [] Required := by
  refine priced 10003 [(323,p 0x32c98a49529071483111ca40e51852882942),(322,p 0x6593149264a0e25061e3148),(645,p 0x6593149264a0e21061e3148),(323,p 0x6592949264a0e21061e2948)] ?_
  decide +kernel

theorem step140928 : Forces 13 101 11 [1,5,9,0,10,4,3,0,8,0,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step140929 : Forces 13 101 11 [1,5,9,0,0,4,3,10,8,0,0,2] [] Required := by
  refine priced 101 [(2,p 0x32c98a48c520628e31462a99041872083902),(10,p 0x65931491e68841842082102),(3,p 0x65729491e2108)] ?_
  decide +kernel

theorem step218556 : Forces 13 101 12 [1,5,9,0,0,4,3,0,8,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step218557 : Forces 13 101 12 [1,5,9,11,0,4,3,0,8,10,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step218558 : Forces 13 101 12 [1,5,9,0,11,4,3,0,8,10,0,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step218559 : Forces 13 101 12 [1,5,9,0,0,4,3,11,8,10,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step311663 : Forces 13 101 13 [1,5,9,0,0,4,3,0,8,10,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step311664 : Forces 13 101 13 [1,5,9,12,0,4,3,0,8,10,11,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step311665 : Forces 13 101 13 [1,5,9,0,12,4,3,0,8,10,11,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step311666 : Forces 13 101 13 [1,5,9,0,0,4,3,12,8,10,11,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step218560 : Forces 13 101 12 [1,5,9,0,0,4,3,0,8,10,11,2] [] Required := by
  refine splitGap ?_ step311663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311664⟩, step311665⟩, True.intro⟩, True.intro⟩, step311666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140930 : Forces 13 101 11 [1,5,9,0,0,4,3,0,8,10,0,2] [] Required := by
  refine splitGap ?_ step218556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218557⟩, step218558⟩, True.intro⟩, True.intro⟩, step218559⟩, True.intro⟩, True.intro⟩, step218560⟩, True.intro⟩
  decide +kernel

theorem step218561 : Forces 13 101 12 [1,5,9,0,0,4,3,0,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step218562 : Forces 13 101 12 [1,5,9,11,0,4,3,0,8,0,10,2] [] Required := by
  refine priced 16 [(1,p 0x3262924c941c4a0c3c72902946),(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e2948)] ?_
  decide +kernel

theorem step218563 : Forces 13 101 12 [1,5,9,0,11,4,3,0,8,0,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step218564 : Forces 13 101 12 [1,5,9,0,0,4,3,11,8,0,10,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step382857 : Forces 13 101 14 [1,5,9,0,0,4,3,0,8,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step382858 : Forces 13 101 14 [1,5,9,13,0,4,3,0,8,11,10,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step382859 : Forces 13 101 14 [1,5,9,0,13,4,3,0,8,11,10,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step382860 : Forces 13 101 14 [1,5,9,0,0,4,3,13,8,11,10,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step311667 : Forces 13 101 13 [1,5,9,0,0,4,3,0,8,11,10,2] [] Required := by
  refine splitGap ?_ step382857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382858⟩, step382859⟩, True.intro⟩, True.intro⟩, step382860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218565 : Forces 13 101 12 [1,5,9,0,0,4,3,0,8,11,10,2] [] Required := by
  refine advance 10 12 ?_ step311667
  decide +kernel

theorem step140931 : Forces 13 101 11 [1,5,9,0,0,4,3,0,8,0,10,2] [] Required := by
  refine splitGap ?_ step218561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218562⟩, step218563⟩, True.intro⟩, True.intro⟩, step218564⟩, True.intro⟩, step218565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80284 : Forces 13 101 10 [1,5,9,0,0,4,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step140926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140927⟩, step140928⟩, True.intro⟩, True.intro⟩, step140929⟩, True.intro⟩, step140930⟩, step140931⟩, True.intro⟩
  decide +kernel

theorem step80285 : Forces 13 101 10 [1,5,0,9,0,4,3,0,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a4a0e25061e394834418820c2),(1,p 0x65931492a4a0e25061e394824418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step80286 : Forces 13 101 10 [1,5,0,0,9,4,3,0,8,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65931492a4a0e250610828f2c418820c2),(1,p 0x64a52818c6)] ?_
  decide +kernel

theorem step80287 : Forces 13 101 10 [1,5,0,0,0,4,3,9,8,0,0,2] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step140932 : Forces 13 101 11 [1,5,0,0,0,4,3,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step218566 : Forces 13 101 12 [1,5,10,0,0,4,3,0,8,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step218567 : Forces 13 101 12 [1,5,10,11,0,4,3,0,8,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step218568 : Forces 13 101 12 [1,5,10,0,11,4,3,0,8,9,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step218569 : Forces 13 101 12 [1,5,10,0,0,4,3,11,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step311668 : Forces 13 101 13 [1,5,10,0,0,4,3,0,8,9,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step311669 : Forces 13 101 13 [1,5,10,12,0,4,3,0,8,9,11,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step311670 : Forces 13 101 13 [1,5,10,0,12,4,3,0,8,9,11,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step311671 : Forces 13 101 13 [1,5,10,0,0,4,3,12,8,9,11,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step218570 : Forces 13 101 12 [1,5,10,0,0,4,3,0,8,9,11,2] [] Required := by
  refine splitGap ?_ step311668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311669⟩, step311670⟩, True.intro⟩, True.intro⟩, step311671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140933 : Forces 13 101 11 [1,5,10,0,0,4,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step218566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218567⟩, step218568⟩, True.intro⟩, True.intro⟩, step218569⟩, True.intro⟩, True.intro⟩, step218570⟩, True.intro⟩
  decide +kernel

theorem step140934 : Forces 13 101 11 [1,5,0,10,0,4,3,0,8,9,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step140935 : Forces 13 101 11 [1,5,0,0,10,4,3,0,8,9,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140936 : Forces 13 101 11 [1,5,0,0,0,4,3,10,8,9,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step218571 : Forces 13 101 12 [1,5,0,0,0,4,3,0,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step218572 : Forces 13 101 12 [1,5,11,0,0,4,3,0,8,9,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step218573 : Forces 13 101 12 [1,5,0,11,0,4,3,0,8,9,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step382861 : Forces 13 101 14 [1,5,0,0,11,4,3,0,8,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step382862 : Forces 13 101 14 [1,5,13,0,11,4,3,0,8,9,10,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step382863 : Forces 13 101 14 [1,5,0,13,11,4,3,0,8,9,10,2] [] Required := by
  refine priced 9996 [(222,p 0x19310718830a4144a083c718838c2),(1111,p 0x4c941c420c24418820c2)] ?_
  decide +kernel

theorem step382864 : Forces 13 101 14 [1,5,0,0,11,4,3,13,8,9,10,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step311672 : Forces 13 101 13 [1,5,0,0,11,4,3,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step382861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382862⟩, step382863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218574 : Forces 13 101 12 [1,5,0,0,11,4,3,0,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step311672
  decide +kernel

theorem step218575 : Forces 13 101 12 [1,5,0,0,0,4,3,11,8,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step140937 : Forces 13 101 11 [1,5,0,0,0,4,3,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step218571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218572⟩, step218573⟩, step218574⟩, True.intro⟩, True.intro⟩, step218575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80288 : Forces 13 101 10 [1,5,0,0,0,4,3,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step140932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140933⟩, step140934⟩, step140935⟩, True.intro⟩, True.intro⟩, step140936⟩, True.intro⟩, True.intro⟩, step140937⟩, True.intro⟩
  decide +kernel

theorem step140938 : Forces 13 101 11 [1,5,0,0,0,4,3,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step311673 : Forces 13 101 13 [1,5,10,0,0,4,3,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311674 : Forces 13 101 13 [1,5,10,12,0,4,3,0,8,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step311675 : Forces 13 101 13 [1,5,10,0,12,4,3,0,8,0,9,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step311676 : Forces 13 101 13 [1,5,10,0,0,4,3,12,8,0,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step382865 : Forces 13 101 14 [1,5,10,0,0,4,3,0,8,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step382866 : Forces 13 101 14 [1,5,10,13,0,4,3,0,8,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step382867 : Forces 13 101 14 [1,5,10,0,13,4,3,0,8,12,9,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step382868 : Forces 13 101 14 [1,5,10,0,0,4,3,13,8,12,9,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step311677 : Forces 13 101 13 [1,5,10,0,0,4,3,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step382865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step382866⟩, step382867⟩, True.intro⟩, True.intro⟩, step382868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218576 : Forces 13 101 12 [1,5,10,0,0,4,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step311673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311674⟩, step311675⟩, True.intro⟩, True.intro⟩, step311676⟩, True.intro⟩, step311677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140939 : Forces 13 101 11 [1,5,10,0,0,4,3,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218576
  decide +kernel

theorem step140940 : Forces 13 101 11 [1,5,0,10,0,4,3,0,8,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step311678 : Forces 13 101 13 [1,5,0,0,10,4,3,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311679 : Forces 13 101 13 [1,5,12,0,10,4,3,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step311680 : Forces 13 101 13 [1,5,0,12,10,4,3,0,8,0,9,2] [] Required := by
  refine priced 7 [(1,p 0x64c5249928389418420a2c418820c2)] ?_
  decide +kernel

theorem step311681 : Forces 13 101 13 [1,5,0,0,10,4,3,12,8,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x19314914a40f24418820c2),(1,p 0xc94a48b1c318818c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step382869 : Forces 13 101 14 [1,5,0,0,10,4,3,0,8,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step439926 : Forces 13 101 16 [1,5,13,0,10,4,3,0,8,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step439927 : Forces 13 101 16 [1,5,13,15,10,4,3,0,8,12,9,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step439928 : Forces 13 101 16 [1,5,13,0,10,4,3,15,8,12,9,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step421500 : Forces 13 101 15 [1,5,13,0,10,4,3,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step439926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382870 : Forces 13 101 14 [1,5,13,0,10,4,3,0,8,12,9,2] [] Required := by
  refine advance 4 6 ?_ step421500
  decide +kernel

theorem step382871 : Forces 13 101 14 [1,5,0,13,10,4,3,0,8,12,9,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step382872 : Forces 13 101 14 [1,5,0,0,10,4,3,13,8,12,9,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step311682 : Forces 13 101 13 [1,5,0,0,10,4,3,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step382869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382870⟩, step382871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218577 : Forces 13 101 12 [1,5,0,0,10,4,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step311678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311679⟩, step311680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311681⟩, True.intro⟩, step311682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140941 : Forces 13 101 11 [1,5,0,0,10,4,3,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218577
  decide +kernel

theorem step140942 : Forces 13 101 11 [1,5,0,0,0,4,3,10,8,0,9,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4d33c618830c2),(689,p 0x64c524529044d24418820c2),(345,p 0x1218c6)] ?_
  decide +kernel

theorem step311683 : Forces 13 101 13 [1,5,0,0,0,4,3,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step311684 : Forces 13 101 13 [1,5,12,0,0,4,3,0,8,10,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step311685 : Forces 13 101 13 [1,5,0,12,0,4,3,0,8,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step311686 : Forces 13 101 13 [1,5,0,0,12,4,3,0,8,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311687 : Forces 13 101 13 [1,5,0,0,0,4,3,12,8,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step218578 : Forces 13 101 12 [1,5,0,0,0,4,3,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step311683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311684⟩, step311685⟩, step311686⟩, True.intro⟩, True.intro⟩, step311687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140943 : Forces 13 101 11 [1,5,0,0,0,4,3,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step218578
  decide +kernel

theorem step80289 : Forces 13 101 10 [1,5,0,0,0,4,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step140938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140939⟩, step140940⟩, step140941⟩, True.intro⟩, True.intro⟩, step140942⟩, True.intro⟩, step140943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38307 : Forces 13 101 9 [1,5,0,0,0,4,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step80283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80284⟩, step80285⟩, step80286⟩, True.intro⟩, True.intro⟩, step80287⟩, True.intro⟩, step80288⟩, step80289⟩, True.intro⟩
  decide +kernel

theorem step80290 : Forces 13 101 10 [1,5,0,0,0,4,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step140944 : Forces 13 101 11 [1,5,9,0,0,4,3,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step140945 : Forces 13 101 11 [1,5,9,10,0,4,3,0,0,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step140946 : Forces 13 101 11 [1,5,9,0,10,4,3,0,0,8,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step140947 : Forces 13 101 11 [1,5,9,0,0,4,3,10,0,8,0,2] [] Required := by
  refine priced 9996 [(172,p 0x3262d464c4a0624e31262a99041882084102),(345,p 0x3262d454a4a0524e25262268841842082102),(345,p 0x19316a2a525025271e58841842082102),(2586,p 0x62d62529162108)] ?_
  decide +kernel

theorem step218579 : Forces 13 101 12 [1,5,9,0,0,4,3,0,10,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step218580 : Forces 13 101 12 [1,5,9,11,0,4,3,0,10,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step218581 : Forces 13 101 12 [1,5,9,0,11,4,3,0,10,8,0,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step218582 : Forces 13 101 12 [1,5,9,0,0,4,3,11,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step218583 : Forces 13 101 12 [1,5,9,0,0,4,3,0,10,8,11,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x89083884187922106)] ?_
  decide +kernel

theorem step140948 : Forces 13 101 11 [1,5,9,0,0,4,3,0,10,8,0,2] [] Required := by
  refine splitGap ?_ step218579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218580⟩, step218581⟩, True.intro⟩, True.intro⟩, step218582⟩, True.intro⟩, True.intro⟩, step218583⟩, True.intro⟩
  decide +kernel

theorem step140949 : Forces 13 101 11 [1,5,9,0,0,4,3,0,0,8,10,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step80291 : Forces 13 101 10 [1,5,9,0,0,4,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step140944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140945⟩, step140946⟩, True.intro⟩, True.intro⟩, step140947⟩, step140948⟩, True.intro⟩, step140949⟩, True.intro⟩
  decide +kernel

theorem step140950 : Forces 13 101 11 [1,5,0,9,0,4,3,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step140951 : Forces 13 101 11 [1,5,10,9,0,4,3,0,0,8,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step140952 : Forces 13 101 11 [1,5,0,9,10,4,3,0,0,8,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d4659310714830941442083c718838c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step140953 : Forces 13 101 11 [1,5,0,9,0,4,3,10,0,8,0,2] [] Required := by
  refine priced 34 [(1,p 0x3262d464c4a0624e312626414844718838c2),(1,p 0x3262d464a4a0524e252622394824418820c2),(2,p 0x19316a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step140954 : Forces 13 101 11 [1,5,0,9,0,4,3,0,10,8,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step218584 : Forces 13 101 12 [1,5,0,9,0,4,3,0,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218585 : Forces 13 101 12 [1,5,11,9,0,4,3,0,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step218586 : Forces 13 101 12 [1,5,0,9,11,4,3,0,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step218587 : Forces 13 101 12 [1,5,0,9,0,4,3,11,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step218588 : Forces 13 101 12 [1,5,0,9,0,4,3,0,11,8,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140955 : Forces 13 101 11 [1,5,0,9,0,4,3,0,0,8,10,2] [] Required := by
  refine splitGap ?_ step218584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218585⟩, True.intro⟩, step218586⟩, True.intro⟩, True.intro⟩, step218587⟩, step218588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80292 : Forces 13 101 10 [1,5,0,9,0,4,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step140950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140951⟩, True.intro⟩, step140952⟩, True.intro⟩, True.intro⟩, step140953⟩, step140954⟩, True.intro⟩, step140955⟩, True.intro⟩
  decide +kernel

theorem step80293 : Forces 13 101 10 [1,5,0,0,9,4,3,0,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cb2620e31061482913c718838c2),(238,p 0x3262d4655210710830f24318818c2),(238,p 0x3262d4551210710830f24318818c2),(238,p 0x3262d4551210710830d24318818c2),(596,p 0x64c5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step80294 : Forces 13 101 10 [1,5,0,0,0,4,3,9,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0x64c5a8c98940c49c624c55344718838c2),(214,p 0x64c5a8c94940a49c524c44f24418820c2),(588,p 0x19316a2a4a503c924318818c2),(1230,p 0x316b1218c6)] ?_
  decide +kernel

theorem step140956 : Forces 13 101 11 [1,5,0,0,0,4,3,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step218589 : Forces 13 101 12 [1,5,10,0,0,4,3,0,9,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step218590 : Forces 13 101 12 [1,5,10,11,0,4,3,0,9,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step218591 : Forces 13 101 12 [1,5,10,0,11,4,3,0,9,8,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step218592 : Forces 13 101 12 [1,5,10,0,0,4,3,11,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step311688 : Forces 13 101 13 [1,5,10,0,0,4,3,0,9,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step311689 : Forces 13 101 13 [1,5,10,12,0,4,3,0,9,8,11,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step311690 : Forces 13 101 13 [1,5,10,0,12,4,3,0,9,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step311691 : Forces 13 101 13 [1,5,10,0,0,4,3,12,9,8,11,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step218593 : Forces 13 101 12 [1,5,10,0,0,4,3,0,9,8,11,2] [] Required := by
  refine splitGap ?_ step311688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311689⟩, step311690⟩, True.intro⟩, True.intro⟩, step311691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140957 : Forces 13 101 11 [1,5,10,0,0,4,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step218589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218590⟩, step218591⟩, True.intro⟩, True.intro⟩, step218592⟩, True.intro⟩, True.intro⟩, step218593⟩, True.intro⟩
  decide +kernel

theorem step140958 : Forces 13 101 11 [1,5,0,10,0,4,3,0,9,8,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step140959 : Forces 13 101 11 [1,5,0,0,10,4,3,0,9,8,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step140960 : Forces 13 101 11 [1,5,0,0,0,4,3,10,9,8,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step218594 : Forces 13 101 12 [1,5,0,0,0,4,3,0,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step218595 : Forces 13 101 12 [1,5,11,0,0,4,3,0,9,8,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step218596 : Forces 13 101 12 [1,5,0,11,0,4,3,0,9,8,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step218597 : Forces 13 101 12 [1,5,0,0,11,4,3,0,9,8,10,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step218598 : Forces 13 101 12 [1,5,0,0,0,4,3,11,9,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step140961 : Forces 13 101 11 [1,5,0,0,0,4,3,0,9,8,10,2] [] Required := by
  refine splitGap ?_ step218594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218595⟩, step218596⟩, step218597⟩, True.intro⟩, True.intro⟩, step218598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80295 : Forces 13 101 10 [1,5,0,0,0,4,3,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step140956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140957⟩, step140958⟩, step140959⟩, True.intro⟩, True.intro⟩, step140960⟩, True.intro⟩, True.intro⟩, step140961⟩, True.intro⟩
  decide +kernel

theorem step140962 : Forces 13 101 11 [1,5,0,0,0,4,3,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step140963 : Forces 13 101 11 [1,5,10,0,0,4,3,0,0,8,9,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step311692 : Forces 13 101 13 [1,5,0,10,0,4,3,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step311693 : Forces 13 101 13 [1,5,12,10,0,4,3,0,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step311694 : Forces 13 101 13 [1,5,0,10,12,4,3,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311695 : Forces 13 101 13 [1,5,0,10,0,4,3,12,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step382873 : Forces 13 101 14 [1,5,0,10,0,4,3,0,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382874 : Forces 13 101 14 [1,5,13,10,0,4,3,0,12,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382875 : Forces 13 101 14 [1,5,0,10,13,4,3,0,12,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382876 : Forces 13 101 14 [1,5,0,10,0,4,3,13,12,8,9,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step311696 : Forces 13 101 13 [1,5,0,10,0,4,3,0,12,8,9,2] [] Required := by
  refine splitGap ?_ step382873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382874⟩, True.intro⟩, step382875⟩, True.intro⟩, True.intro⟩, step382876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218599 : Forces 13 101 12 [1,5,0,10,0,4,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step311692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311693⟩, True.intro⟩, step311694⟩, True.intro⟩, True.intro⟩, step311695⟩, step311696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140964 : Forces 13 101 11 [1,5,0,10,0,4,3,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218599
  decide +kernel

theorem step140965 : Forces 13 101 11 [1,5,0,0,10,4,3,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step140966 : Forces 13 101 11 [1,5,0,0,0,4,3,10,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step311697 : Forces 13 101 13 [1,5,0,0,0,4,3,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step311698 : Forces 13 101 13 [1,5,12,0,0,4,3,0,10,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step382877 : Forces 13 101 14 [1,5,0,12,0,4,3,0,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382878 : Forces 13 101 14 [1,5,13,12,0,4,3,0,10,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step382879 : Forces 13 101 14 [1,5,0,12,13,4,3,0,10,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step382880 : Forces 13 101 14 [1,5,0,12,0,4,3,13,10,8,9,2] [] Required := by
  refine priced 7 [(1,p 0x22394824418820c2)] ?_
  decide +kernel

theorem step311699 : Forces 13 101 13 [1,5,0,12,0,4,3,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step382877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382878⟩, True.intro⟩, step382879⟩, True.intro⟩, True.intro⟩, step382880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311700 : Forces 13 101 13 [1,5,0,0,12,4,3,0,10,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step311701 : Forces 13 101 13 [1,5,0,0,0,4,3,12,10,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step218600 : Forces 13 101 12 [1,5,0,0,0,4,3,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step311697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311698⟩, step311699⟩, step311700⟩, True.intro⟩, True.intro⟩, step311701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140967 : Forces 13 101 11 [1,5,0,0,0,4,3,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step218600
  decide +kernel

theorem step80296 : Forces 13 101 10 [1,5,0,0,0,4,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step140962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140963⟩, step140964⟩, step140965⟩, True.intro⟩, True.intro⟩, step140966⟩, step140967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38308 : Forces 13 101 9 [1,5,0,0,0,4,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step80290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80291⟩, step80292⟩, step80293⟩, True.intro⟩, True.intro⟩, step80294⟩, step80295⟩, True.intro⟩, step80296⟩, True.intro⟩
  decide +kernel

end Pure13L101
