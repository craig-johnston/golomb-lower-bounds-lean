import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78235 : Forces 13 101 10 [1,5,0,8,0,3,4,0,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78236 : Forces 13 101 10 [1,5,9,8,0,3,4,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb2ca64a0e21061e3148),(1,p 0xcb2aa64a0e21061e3148)] ?_
  decide +kernel

theorem step78237 : Forces 13 101 10 [1,5,0,8,9,3,4,0,0,0,0,2] [] Required := by
  refine priced 9999 [(86,p 0x659659310718830c4144a0844818840c2),(29,p 0x65965931071883094144a0844818840c2),(86,p 0x32cb2c98838c4184a0a3c718838c2),(891,p 0x196594c941c420c24418820c2),(431,p 0xcb29a6420e1c318818c2)] ?_
  decide +kernel

theorem step78238 : Forces 13 101 10 [1,5,0,8,0,3,4,9,0,0,0,2] [] Required := by
  refine priced 10003 [(286,p 0x65964a4a0524e292622394824418820c2),(1143,p 0x6595494a04a4e252622394824418820c2),(1428,p 0x195494a418c6),(857,p 0x2e5294)] ?_
  decide +kernel

theorem step78239 : Forces 13 101 10 [1,5,0,8,0,3,4,0,9,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a4a0e25061e394834418820c2),(1,p 0x65931492a4a0e25061e394824418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step138546 : Forces 13 101 11 [1,5,0,8,0,3,4,0,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step138547 : Forces 13 101 11 [1,5,10,8,0,3,4,0,0,9,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e3148),(833,p 0x19316a2a9908388418314a)] ?_
  decide +kernel

theorem step138548 : Forces 13 101 11 [1,5,0,8,10,3,4,0,0,9,0,2] [] Required := by
  refine priced 3332 [(66,p 0x3262d4659310718830a414520844718838c2),(53,p 0x3262d46552907148309414420844718838c2),(238,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step138549 : Forces 13 101 11 [1,5,0,8,0,3,4,10,0,9,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e25262239482c418820c2),(1,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step138550 : Forces 13 101 11 [1,5,0,8,0,3,4,0,10,9,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step215659 : Forces 13 101 12 [1,5,0,8,0,3,4,0,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215660 : Forces 13 101 12 [1,5,11,8,0,3,4,0,0,9,10,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step215661 : Forces 13 101 12 [1,5,0,8,11,3,4,0,0,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step215662 : Forces 13 101 12 [1,5,0,8,0,3,4,11,0,9,10,2] [] Required := by
  refine priced 10002 [(1053,p 0x64a4a04a4e252622394824418820c2),(526,p 0x1525281e314824418820c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step215663 : Forces 13 101 12 [1,5,0,8,0,3,4,0,11,9,10,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step138551 : Forces 13 101 11 [1,5,0,8,0,3,4,0,0,9,10,2] [] Required := by
  refine splitGap ?_ step215659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215660⟩, True.intro⟩, step215661⟩, True.intro⟩, True.intro⟩, step215662⟩, step215663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78240 : Forces 13 101 10 [1,5,0,8,0,3,4,0,0,9,0,2] [] Required := by
  refine splitGap ?_ step138546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138547⟩, True.intro⟩, step138548⟩, True.intro⟩, True.intro⟩, step138549⟩, step138550⟩, True.intro⟩, step138551⟩, True.intro⟩
  decide +kernel

theorem step138552 : Forces 13 101 11 [1,5,0,8,0,3,4,0,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step138553 : Forces 13 101 11 [1,5,10,8,0,3,4,0,0,0,9,2] [] Required := by
  refine priced 9999 [(417,p 0x32ca64a0e25061e3148),(416,p 0x32ca64a0e21061e3148),(417,p 0x32aa64a0e21061e3148),(417,p 0x32aa6420e21061e3148),(416,p 0x32aa6420e21061e2948)] ?_
  decide +kernel

theorem step138554 : Forces 13 101 11 [1,5,0,8,10,3,4,0,0,0,9,2] [] Required := by
  refine priced 10001 [(526,p 0x19655250712830841442083c618830c2),(527,p 0x6594c941c420c24418820c2),(2631,p 0xaa64210)] ?_
  decide +kernel

theorem step138555 : Forces 13 101 11 [1,5,0,8,0,3,4,10,0,0,9,2] [] Required := by
  refine priced 10002 [(625,p 0x1964a4a04a4e252622394824418820c2),(208,p 0x195494a04a4e252622394824418820c2),(625,p 0x195494a04a4e25261e314824418820c2),(209,p 0xcaa4a5025271e314824418820c2),(1458,p 0x5294)] ?_
  decide +kernel

theorem step138556 : Forces 13 101 11 [1,5,0,8,0,3,4,0,10,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step308493 : Forces 13 101 13 [1,5,0,8,0,3,4,0,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308494 : Forces 13 101 13 [1,5,12,8,0,3,4,0,0,10,9,2] [] Required := by
  refine priced 4 [(1,p 0xaa6420e21061e2948)] ?_
  decide +kernel

theorem step308495 : Forces 13 101 13 [1,5,0,8,12,3,4,0,0,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step308496 : Forces 13 101 13 [1,5,0,8,0,3,4,12,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step308497 : Forces 13 101 13 [1,5,0,8,0,3,4,0,12,10,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step215664 : Forces 13 101 12 [1,5,0,8,0,3,4,0,0,10,9,2] [] Required := by
  refine splitGap ?_ step308493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308494⟩, True.intro⟩, step308495⟩, True.intro⟩, True.intro⟩, step308496⟩, step308497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138557 : Forces 13 101 11 [1,5,0,8,0,3,4,0,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step215664
  decide +kernel

theorem step78241 : Forces 13 101 10 [1,5,0,8,0,3,4,0,0,0,9,2] [] Required := by
  refine splitGap ?_ step138552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138553⟩, True.intro⟩, step138554⟩, True.intro⟩, True.intro⟩, step138555⟩, step138556⟩, step138557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37092 : Forces 13 101 9 [1,5,0,8,0,3,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step78235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78236⟩, True.intro⟩, step78237⟩, True.intro⟩, True.intro⟩, step78238⟩, step78239⟩, step78240⟩, step78241⟩, True.intro⟩
  decide +kernel

theorem step37093 : Forces 13 101 9 [1,5,0,0,8,3,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(278,p 0xcb2cb2620e31061482913c718838c2),(185,p 0xcb2cb2520e29061282913c718838c2),(463,p 0x659551210710830d1c318818c2),(741,p 0x1955321081218c6),(926,p 0x195494a418c6)] ?_
  decide +kernel

theorem step37094 : Forces 13 101 9 [1,5,0,0,0,3,4,8,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0xcb2b94940949c4a4c44f24418820c2),(667,p 0xcb24a522c91c318818c2)] ?_
  decide +kernel

theorem step78242 : Forces 13 101 10 [1,5,0,0,0,3,4,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step138558 : Forces 13 101 11 [1,5,9,0,0,3,4,0,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step138559 : Forces 13 101 11 [1,5,9,10,0,3,4,0,8,0,0,2] [] Required := by
  refine priced 5002 [(54,p 0x32c98a499290714831320a40e51872883942),(215,p 0x6593149264a0e25061e3148),(376,p 0x6593149264a0e21061e3148),(215,p 0x6592949264a0e21061e3148)] ?_
  decide +kernel

theorem step138560 : Forces 13 101 11 [1,5,9,0,10,3,4,0,8,0,0,2] [] Required := by
  refine priced 10007 [(303,p 0x32c98a499310718830a41499041872083902),(152,p 0x32c98a497290714830941478e41872083902),(1818,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step138561 : Forces 13 101 11 [1,5,9,0,0,3,4,10,8,0,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step215665 : Forces 13 101 12 [1,5,9,0,0,3,4,0,8,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step215666 : Forces 13 101 12 [1,5,9,11,0,3,4,0,8,10,0,2] [] Required := by
  refine priced 10004 [(76,p 0x19316a18b495290714831320a40e51872883942),(227,p 0x64c5a862d254a41c520c4472902946),(1364,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step215667 : Forces 13 101 12 [1,5,9,0,11,3,4,0,8,10,0,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step215668 : Forces 13 101 12 [1,5,9,0,0,3,4,11,8,10,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step308498 : Forces 13 101 13 [1,5,9,0,0,3,4,0,8,10,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step308499 : Forces 13 101 13 [1,5,9,12,0,3,4,0,8,10,11,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step308500 : Forces 13 101 13 [1,5,9,0,12,3,4,0,8,10,11,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step308501 : Forces 13 101 13 [1,5,9,0,0,3,4,12,8,10,11,2] [] Required := by
  refine priced 18 [(1,p 0x2278a41852082902),(1,p 0x1e68841842082102),(1,p 0x1a2908)] ?_
  decide +kernel

theorem step215669 : Forces 13 101 12 [1,5,9,0,0,3,4,0,8,10,11,2] [] Required := by
  refine splitGap ?_ step308498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308499⟩, step308500⟩, True.intro⟩, True.intro⟩, step308501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138562 : Forces 13 101 11 [1,5,9,0,0,3,4,0,8,10,0,2] [] Required := by
  refine splitGap ?_ step215665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215666⟩, step215667⟩, True.intro⟩, True.intro⟩, step215668⟩, True.intro⟩, True.intro⟩, step215669⟩, True.intro⟩
  decide +kernel

theorem step215670 : Forces 13 101 12 [1,5,9,0,0,3,4,0,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step215671 : Forces 13 101 12 [1,5,9,11,0,3,4,0,8,0,10,2] [] Required := by
  refine priced 10000 [(263,p 0x3262924c941c4a0c3c72903146),(526,p 0x193149264a0e25061e3148),(527,p 0x193149264a0e21061e3148),(526,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step215672 : Forces 13 101 12 [1,5,9,0,11,3,4,0,8,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step215673 : Forces 13 101 12 [1,5,9,0,0,3,4,11,8,0,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step380660 : Forces 13 101 14 [1,5,9,0,0,3,4,0,8,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step380661 : Forces 13 101 14 [1,5,9,13,0,3,4,0,8,11,10,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e3148)] ?_
  decide +kernel

theorem step380662 : Forces 13 101 14 [1,5,9,0,13,3,4,0,8,11,10,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step380663 : Forces 13 101 14 [1,5,9,0,0,3,4,13,8,11,10,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step308502 : Forces 13 101 13 [1,5,9,0,0,3,4,0,8,11,10,2] [] Required := by
  refine splitGap ?_ step380660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380661⟩, step380662⟩, True.intro⟩, True.intro⟩, step380663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215674 : Forces 13 101 12 [1,5,9,0,0,3,4,0,8,11,10,2] [] Required := by
  refine advance 10 12 ?_ step308502
  decide +kernel

theorem step138563 : Forces 13 101 11 [1,5,9,0,0,3,4,0,8,0,10,2] [] Required := by
  refine splitGap ?_ step215670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215671⟩, step215672⟩, True.intro⟩, True.intro⟩, step215673⟩, True.intro⟩, step215674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78243 : Forces 13 101 10 [1,5,9,0,0,3,4,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step138558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138559⟩, step138560⟩, True.intro⟩, True.intro⟩, step138561⟩, True.intro⟩, step138562⟩, step138563⟩, True.intro⟩
  decide +kernel

theorem step78244 : Forces 13 101 10 [1,5,0,9,0,3,4,0,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a4a0e25061e394834418820c2),(1,p 0x65931492a4a0e25061e394824418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78245 : Forces 13 101 10 [1,5,0,0,9,3,4,0,8,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x65931492a4a0e250610828f2c418820c2),(1,p 0x64a52818c6)] ?_
  decide +kernel

theorem step78246 : Forces 13 101 10 [1,5,0,0,0,3,4,9,8,0,0,2] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step138564 : Forces 13 101 11 [1,5,0,0,0,3,4,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215675 : Forces 13 101 12 [1,5,10,0,0,3,4,0,8,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step215676 : Forces 13 101 12 [1,5,10,11,0,3,4,0,8,9,0,2] [] Required := by
  refine priced 10004 [(76,p 0x19316a18b495290714831320a40e51872883942),(227,p 0x64c5a862d254a41c520c4472902946),(1364,p 0x3262d43169264a0e21061e3148)] ?_
  decide +kernel

theorem step215677 : Forces 13 101 12 [1,5,10,0,11,3,4,0,8,9,0,2] [] Required := by
  refine priced 9998 [(357,p 0x19316a18b499310718830a41498e41872083902),(2857,p 0x18b5884202108)] ?_
  decide +kernel

theorem step215678 : Forces 13 101 12 [1,5,10,0,0,3,4,11,8,9,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step308503 : Forces 13 101 13 [1,5,10,0,0,3,4,0,8,9,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step308504 : Forces 13 101 13 [1,5,10,12,0,3,4,0,8,9,11,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step308505 : Forces 13 101 13 [1,5,10,0,12,3,4,0,8,9,11,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308506 : Forces 13 101 13 [1,5,10,0,0,3,4,12,8,9,11,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step215679 : Forces 13 101 12 [1,5,10,0,0,3,4,0,8,9,11,2] [] Required := by
  refine splitGap ?_ step308503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308504⟩, step308505⟩, True.intro⟩, True.intro⟩, step308506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138565 : Forces 13 101 11 [1,5,10,0,0,3,4,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step215675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215676⟩, step215677⟩, True.intro⟩, True.intro⟩, step215678⟩, True.intro⟩, True.intro⟩, step215679⟩, True.intro⟩
  decide +kernel

theorem step138566 : Forces 13 101 11 [1,5,0,10,0,3,4,0,8,9,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step138567 : Forces 13 101 11 [1,5,0,0,10,3,4,0,8,9,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step138568 : Forces 13 101 11 [1,5,0,0,0,3,4,10,8,9,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step215680 : Forces 13 101 12 [1,5,0,0,0,3,4,0,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215681 : Forces 13 101 12 [1,5,11,0,0,3,4,0,8,9,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step215682 : Forces 13 101 12 [1,5,0,11,0,3,4,0,8,9,10,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step380664 : Forces 13 101 14 [1,5,0,0,11,3,4,0,8,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step380665 : Forces 13 101 14 [1,5,13,0,11,3,4,0,8,9,10,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step380666 : Forces 13 101 14 [1,5,0,13,11,3,4,0,8,9,10,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step380667 : Forces 13 101 14 [1,5,0,0,11,3,4,13,8,9,10,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step308507 : Forces 13 101 13 [1,5,0,0,11,3,4,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step380664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380665⟩, step380666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215683 : Forces 13 101 12 [1,5,0,0,11,3,4,0,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step308507
  decide +kernel

theorem step215684 : Forces 13 101 12 [1,5,0,0,0,3,4,11,8,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step138569 : Forces 13 101 11 [1,5,0,0,0,3,4,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step215680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215681⟩, step215682⟩, step215683⟩, True.intro⟩, True.intro⟩, step215684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78247 : Forces 13 101 10 [1,5,0,0,0,3,4,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step138564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138565⟩, step138566⟩, step138567⟩, True.intro⟩, True.intro⟩, step138568⟩, True.intro⟩, True.intro⟩, step138569⟩, True.intro⟩
  decide +kernel

theorem step138570 : Forces 13 101 11 [1,5,0,0,0,3,4,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step308508 : Forces 13 101 13 [1,5,10,0,0,3,4,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308509 : Forces 13 101 13 [1,5,10,12,0,3,4,0,8,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step308510 : Forces 13 101 13 [1,5,10,0,12,3,4,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step308511 : Forces 13 101 13 [1,5,10,0,0,3,4,12,8,0,9,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step380668 : Forces 13 101 14 [1,5,10,0,0,3,4,0,8,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step380669 : Forces 13 101 14 [1,5,10,13,0,3,4,0,8,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step380670 : Forces 13 101 14 [1,5,10,0,13,3,4,0,8,12,9,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step380671 : Forces 13 101 14 [1,5,10,0,0,3,4,13,8,12,9,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step308512 : Forces 13 101 13 [1,5,10,0,0,3,4,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step380668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380669⟩, step380670⟩, True.intro⟩, True.intro⟩, step380671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215685 : Forces 13 101 12 [1,5,10,0,0,3,4,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step308508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308509⟩, step308510⟩, True.intro⟩, True.intro⟩, step308511⟩, True.intro⟩, step308512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138571 : Forces 13 101 11 [1,5,10,0,0,3,4,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step215685
  decide +kernel

theorem step138572 : Forces 13 101 11 [1,5,0,10,0,3,4,0,8,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step138573 : Forces 13 101 11 [1,5,0,0,10,3,4,0,8,0,9,2] [] Required := by
  refine priced 9995 [(526,p 0x19314932620e31061482913c718838c2),(263,p 0x14a5091c318818c2),(790,p 0x294a1218c6),(526,p 0xa52818c6)] ?_
  decide +kernel

theorem step138574 : Forces 13 101 11 [1,5,0,0,0,3,4,10,8,0,9,2] [] Required := by
  refine priced 9997 [(217,p 0x19314918a40c51c628c4d13c618830c2),(870,p 0x64c524529044d24418820c2),(652,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step308513 : Forces 13 101 13 [1,5,0,0,0,3,4,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step308514 : Forces 13 101 13 [1,5,12,0,0,3,4,0,8,10,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step308515 : Forces 13 101 13 [1,5,0,12,0,3,4,0,8,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step308516 : Forces 13 101 13 [1,5,0,0,12,3,4,0,8,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step308517 : Forces 13 101 13 [1,5,0,0,0,3,4,12,8,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step215686 : Forces 13 101 12 [1,5,0,0,0,3,4,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step308513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308514⟩, step308515⟩, step308516⟩, True.intro⟩, True.intro⟩, step308517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138575 : Forces 13 101 11 [1,5,0,0,0,3,4,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step215686
  decide +kernel

theorem step78248 : Forces 13 101 10 [1,5,0,0,0,3,4,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step138570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138571⟩, step138572⟩, step138573⟩, True.intro⟩, True.intro⟩, step138574⟩, True.intro⟩, step138575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37095 : Forces 13 101 9 [1,5,0,0,0,3,4,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step78242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78243⟩, step78244⟩, step78245⟩, True.intro⟩, True.intro⟩, step78246⟩, True.intro⟩, step78247⟩, step78248⟩, True.intro⟩
  decide +kernel

theorem step78249 : Forces 13 101 10 [1,5,0,0,0,3,4,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step138576 : Forces 13 101 11 [1,5,9,0,0,3,4,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step138577 : Forces 13 101 11 [1,5,9,10,0,3,4,0,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e3148),(833,p 0x19316a2a9908388418314a)] ?_
  decide +kernel

theorem step138578 : Forces 13 101 11 [1,5,9,0,10,3,4,0,0,8,0,2] [] Required := by
  refine priced 10001 [(275,p 0x3262d4657290714830941488e41872083902),(367,p 0x64c5a8aa6420e2106162106),(1285,p 0x64c5a8aa2420e2106162106),(367,p 0x19316a2a89083884182108)] ?_
  decide +kernel

theorem step138579 : Forces 13 101 11 [1,5,9,0,0,3,4,10,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step215687 : Forces 13 101 12 [1,5,9,0,0,3,4,0,10,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step215688 : Forces 13 101 12 [1,5,9,11,0,3,4,0,10,8,0,2] [] Required := by
  refine priced 9999 [(175,p 0x19316a18b499310716831320a40e51872883942),(1229,p 0x3262d43169264a0e21061e3148),(175,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step215689 : Forces 13 101 12 [1,5,9,0,11,3,4,0,10,8,0,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step215690 : Forces 13 101 12 [1,5,9,0,0,3,4,11,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step215691 : Forces 13 101 12 [1,5,9,0,0,3,4,0,10,8,11,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x89083884187922106)] ?_
  decide +kernel

theorem step138580 : Forces 13 101 11 [1,5,9,0,0,3,4,0,10,8,0,2] [] Required := by
  refine splitGap ?_ step215687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215688⟩, step215689⟩, True.intro⟩, True.intro⟩, step215690⟩, True.intro⟩, True.intro⟩, step215691⟩, True.intro⟩
  decide +kernel

theorem step138581 : Forces 13 101 11 [1,5,9,0,0,3,4,0,0,8,10,2] [] Required := by
  refine priced 10000 [(741,p 0xaa6420e21061e48841842082102),(1481,p 0xaa2420e21061e48841842082102),(741,p 0xaa2420e21061e2108),(370,p 0x1521081e2108)] ?_
  decide +kernel

theorem step78250 : Forces 13 101 10 [1,5,9,0,0,3,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step138576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138577⟩, step138578⟩, True.intro⟩, True.intro⟩, step138579⟩, step138580⟩, True.intro⟩, step138581⟩, True.intro⟩
  decide +kernel

theorem step138582 : Forces 13 101 11 [1,5,0,9,0,3,4,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step138583 : Forces 13 101 11 [1,5,10,9,0,3,4,0,0,8,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x64c5a8aa6420e21061e3148),(833,p 0x19316a2a9908388418314a)] ?_
  decide +kernel

theorem step138584 : Forces 13 101 11 [1,5,0,9,10,3,4,0,0,8,0,2] [] Required := by
  refine priced 3332 [(66,p 0x3262d4659310718830a414520844718838c2),(53,p 0x3262d46552907148309414420844718838c2),(238,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step138585 : Forces 13 101 11 [1,5,0,9,0,3,4,10,0,8,0,2] [] Required := by
  refine priced 34 [(1,p 0x3262d464c4a0624e312626414844718838c2),(1,p 0x3262d464a4a0524e252622394824418820c2),(2,p 0x19316a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step138586 : Forces 13 101 11 [1,5,0,9,0,3,4,0,10,8,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step215692 : Forces 13 101 12 [1,5,0,9,0,3,4,0,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215693 : Forces 13 101 12 [1,5,11,9,0,3,4,0,0,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step215694 : Forces 13 101 12 [1,5,0,9,11,3,4,0,0,8,10,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step215695 : Forces 13 101 12 [1,5,0,9,0,3,4,11,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step215696 : Forces 13 101 12 [1,5,0,9,0,3,4,0,11,8,10,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step138587 : Forces 13 101 11 [1,5,0,9,0,3,4,0,0,8,10,2] [] Required := by
  refine splitGap ?_ step215692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215693⟩, True.intro⟩, step215694⟩, True.intro⟩, True.intro⟩, step215695⟩, step215696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78251 : Forces 13 101 10 [1,5,0,9,0,3,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step138582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138583⟩, True.intro⟩, step138584⟩, True.intro⟩, True.intro⟩, step138585⟩, step138586⟩, True.intro⟩, step138587⟩, True.intro⟩
  decide +kernel

theorem step78252 : Forces 13 101 10 [1,5,0,0,9,3,4,0,0,8,0,2] [] Required := by
  refine priced 10007 [(333,p 0x64c5a8cb2620e31061482913c718838c2),(223,p 0x64c5a8cb2520e29061282913c718838c2),(555,p 0x64c5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step78253 : Forces 13 101 10 [1,5,0,0,0,3,4,9,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0x64c5a8c98940c49c624c55344718838c2),(214,p 0x64c5a8c94940a49c524c44f24418820c2),(588,p 0x19316a2a4a503c924318818c2),(1230,p 0x316b1218c6)] ?_
  decide +kernel

theorem step138588 : Forces 13 101 11 [1,5,0,0,0,3,4,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215697 : Forces 13 101 12 [1,5,10,0,0,3,4,0,9,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step215698 : Forces 13 101 12 [1,5,10,11,0,3,4,0,9,8,0,2] [] Required := by
  refine priced 9999 [(175,p 0x19316a18b499310716831320a40e51872883942),(1229,p 0x3262d43169264a0e21061e3148),(175,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step215699 : Forces 13 101 12 [1,5,10,0,11,3,4,0,9,8,0,2] [] Required := by
  refine priced 9998 [(357,p 0x19316a18b499310718830a41498e41872083902),(2857,p 0x18b5884202108)] ?_
  decide +kernel

theorem step215700 : Forces 13 101 12 [1,5,10,0,0,3,4,11,9,8,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step308518 : Forces 13 101 13 [1,5,10,0,0,3,4,0,9,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step308519 : Forces 13 101 13 [1,5,10,12,0,3,4,0,9,8,11,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step308520 : Forces 13 101 13 [1,5,10,0,12,3,4,0,9,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step308521 : Forces 13 101 13 [1,5,10,0,0,3,4,12,9,8,11,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step215701 : Forces 13 101 12 [1,5,10,0,0,3,4,0,9,8,11,2] [] Required := by
  refine splitGap ?_ step308518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308519⟩, step308520⟩, True.intro⟩, True.intro⟩, step308521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138589 : Forces 13 101 11 [1,5,10,0,0,3,4,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step215697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215698⟩, step215699⟩, True.intro⟩, True.intro⟩, step215700⟩, True.intro⟩, True.intro⟩, step215701⟩, True.intro⟩
  decide +kernel

theorem step138590 : Forces 13 101 11 [1,5,0,10,0,3,4,0,9,8,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step138591 : Forces 13 101 11 [1,5,0,0,10,3,4,0,9,8,0,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step138592 : Forces 13 101 11 [1,5,0,0,0,3,4,10,9,8,0,2] [] Required := by
  refine collision 5 8 8 10 17 ?_
  decide +kernel

theorem step215702 : Forces 13 101 12 [1,5,0,0,0,3,4,0,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step215703 : Forces 13 101 12 [1,5,11,0,0,3,4,0,9,8,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step215704 : Forces 13 101 12 [1,5,0,11,0,3,4,0,9,8,10,2] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step215705 : Forces 13 101 12 [1,5,0,0,11,3,4,0,9,8,10,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step215706 : Forces 13 101 12 [1,5,0,0,0,3,4,11,9,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step138593 : Forces 13 101 11 [1,5,0,0,0,3,4,0,9,8,10,2] [] Required := by
  refine splitGap ?_ step215702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215703⟩, step215704⟩, step215705⟩, True.intro⟩, True.intro⟩, step215706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78254 : Forces 13 101 10 [1,5,0,0,0,3,4,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step138588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138589⟩, step138590⟩, step138591⟩, True.intro⟩, True.intro⟩, step138592⟩, True.intro⟩, True.intro⟩, step138593⟩, True.intro⟩
  decide +kernel

theorem step138594 : Forces 13 101 11 [1,5,0,0,0,3,4,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step138595 : Forces 13 101 11 [1,5,10,0,0,3,4,0,0,8,9,2] [] Required := by
  refine priced 8 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x2a89083884187922106)] ?_
  decide +kernel

theorem step308522 : Forces 13 101 13 [1,5,0,10,0,3,4,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308523 : Forces 13 101 13 [1,5,12,10,0,3,4,0,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308524 : Forces 13 101 13 [1,5,0,10,12,3,4,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step308525 : Forces 13 101 13 [1,5,0,10,0,3,4,12,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step380672 : Forces 13 101 14 [1,5,0,10,0,3,4,0,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380673 : Forces 13 101 14 [1,5,13,10,0,3,4,0,12,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380674 : Forces 13 101 14 [1,5,0,10,13,3,4,0,12,8,9,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step380675 : Forces 13 101 14 [1,5,0,10,0,3,4,13,12,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step308526 : Forces 13 101 13 [1,5,0,10,0,3,4,0,12,8,9,2] [] Required := by
  refine splitGap ?_ step380672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380673⟩, True.intro⟩, step380674⟩, True.intro⟩, True.intro⟩, step380675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215707 : Forces 13 101 12 [1,5,0,10,0,3,4,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step308522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308523⟩, True.intro⟩, step308524⟩, True.intro⟩, True.intro⟩, step308525⟩, step308526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138596 : Forces 13 101 11 [1,5,0,10,0,3,4,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step215707
  decide +kernel

theorem step138597 : Forces 13 101 11 [1,5,0,0,10,3,4,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step138598 : Forces 13 101 11 [1,5,0,0,0,3,4,10,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step308527 : Forces 13 101 13 [1,5,0,0,0,3,4,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step308528 : Forces 13 101 13 [1,5,12,0,0,3,4,0,10,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step380676 : Forces 13 101 14 [1,5,0,12,0,3,4,0,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step380677 : Forces 13 101 14 [1,5,13,12,0,3,4,0,10,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420245 : Forces 13 101 15 [1,5,0,12,13,3,4,0,10,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step420246 : Forces 13 101 15 [1,5,14,12,13,3,4,0,10,8,9,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step420247 : Forces 13 101 15 [1,5,0,12,13,3,4,14,10,8,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step380678 : Forces 13 101 14 [1,5,0,12,13,3,4,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step420245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380679 : Forces 13 101 14 [1,5,0,12,0,3,4,13,10,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step308529 : Forces 13 101 13 [1,5,0,12,0,3,4,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step380676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380677⟩, True.intro⟩, step380678⟩, True.intro⟩, True.intro⟩, step380679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308530 : Forces 13 101 13 [1,5,0,0,12,3,4,0,10,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step308531 : Forces 13 101 13 [1,5,0,0,0,3,4,12,10,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step215708 : Forces 13 101 12 [1,5,0,0,0,3,4,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step308527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308528⟩, step308529⟩, step308530⟩, True.intro⟩, True.intro⟩, step308531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138599 : Forces 13 101 11 [1,5,0,0,0,3,4,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step215708
  decide +kernel

theorem step78255 : Forces 13 101 10 [1,5,0,0,0,3,4,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step138594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138595⟩, step138596⟩, step138597⟩, True.intro⟩, True.intro⟩, step138598⟩, step138599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37096 : Forces 13 101 9 [1,5,0,0,0,3,4,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step78249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78250⟩, step78251⟩, step78252⟩, True.intro⟩, True.intro⟩, step78253⟩, step78254⟩, True.intro⟩, step78255⟩, True.intro⟩
  decide +kernel

end Pure13L101
