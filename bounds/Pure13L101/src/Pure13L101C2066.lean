import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3501 : Forces 13 101 6 [0,1,0,0,0,4,0,3,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e58a310b),(1,p 0x32cb24a504c839879a4883109),(1,p 0x32ca64a504473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step20809 : Forces 13 101 8 [5,1,0,0,0,4,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20810 : Forces 13 101 8 [5,1,7,0,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0xcb2c98941524e62268c41862083102),(217,p 0xcb2a94941120e61e58841842082102),(435,p 0xcb2a94941120e61a58841842082102),(217,p 0xcb2a92941120e61a58841842082102),(435,p 0xcaa99294111ce61a2108),(1087,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step20811 : Forces 13 101 8 [5,1,0,7,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb2c98941524e622414834618828c2),(588,p 0xcb2b94941320e61a314824418820c2),(589,p 0x64a52839ce)] ?_
  decide +kernel

theorem step20812 : Forces 13 101 8 [5,1,0,0,7,4,0,3,0,0,0,2] [] Required := by
  refine priced 10004 [(690,p 0xcb2c98941528e612729134618830c2),(344,p 0x6594c94a088e73091c318818c2),(345,p 0x65525290e18c4),(1035,p 0x325294)] ?_
  decide +kernel

theorem step20813 : Forces 13 101 8 [5,1,0,0,0,4,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20814 : Forces 13 101 8 [5,1,0,0,0,4,0,3,7,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step20815 : Forces 13 101 8 [5,1,0,0,0,4,0,3,0,7,0,2] [] Required := by
  refine priced 50 [(1,p 0xc98b51931282a51cc45134618830c2),(2,p 0xc98b51931282a51cc44f34618828c2),(2,p 0xc98b51529282241cc34d24418818c2),(2,p 0xc98b51525282241cc3491c318818c2)] ?_
  decide +kernel

theorem step47699 : Forces 13 101 9 [5,1,0,0,0,4,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47700 : Forces 13 101 9 [5,1,8,0,0,4,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47701 : Forces 13 101 9 [5,1,0,8,0,4,0,3,0,0,7,2] [] Required := by
  refine priced 10001 [(596,p 0x32c98941528e622414834618828c2),(92,p 0x32c98941324e61e314824418820c2),(138,p 0x32b94941120e61a314824418820c2),(413,p 0x32a92941120e61a294824418818c2),(137,p 0x5294)] ?_
  decide +kernel

theorem step47702 : Forces 13 101 9 [5,1,0,0,8,4,0,3,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98941524e610729134618830c2),(500,p 0x32c98941324e610728d2c518820c2),(334,p 0x194c94a0890730b1c318818c2),(333,p 0x194c94a088e730b1c318818c2),(167,p 0x5294)] ?_
  decide +kernel

theorem step47703 : Forces 13 101 9 [5,1,0,0,0,4,8,3,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x32c94940949c4a4c44d24418820c2),(370,p 0x32a92940949c4a4c44d24418820c2),(1111,p 0xca64a5034b1c318818c2),(1111,p 0x2108)] ?_
  decide +kernel

theorem step47704 : Forces 13 101 9 [5,1,0,0,0,4,0,3,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a49cc4cf2c518828c2),(527,p 0x32629231482649cc44d2c518820c2),(526,p 0x48e18c4)] ?_
  decide +kernel

theorem step163642 : Forces 13 101 11 [5,1,0,0,0,4,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163643 : Forces 13 101 11 [5,1,10,0,0,4,0,3,0,8,7,2] [] Required := by
  refine priced 16 [(1,p 0xc98941324e62268c41862082102),(2,p 0x5494a0890730d24420c2104)] ?_
  decide +kernel

theorem step163644 : Forces 13 101 11 [5,1,0,10,0,4,0,3,0,8,7,2] [] Required := by
  refine priced 10003 [(455,p 0xc98941528e622414834618828c2),(113,p 0xc98941324e622314824418820c2),(796,p 0xa94941120e61a314824418818c2),(113,p 0x264a50448398314a1c318818c2)] ?_
  decide +kernel

theorem step250691 : Forces 13 101 12 [5,1,0,0,10,4,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250692 : Forces 13 101 12 [5,1,11,0,10,4,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step250693 : Forces 13 101 12 [5,1,0,11,10,4,0,3,0,8,7,2] [] Required := by
  refine priced 9999 [(533,p 0x64c4a0a94730939441c834618830c2),(267,p 0x64c4a0992730839439c834618830c2),(133,p 0x2a4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step250694 : Forces 13 101 12 [5,1,0,0,10,4,11,3,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step250695 : Forces 13 101 12 [5,1,0,0,10,4,0,3,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step163645 : Forces 13 101 11 [5,1,0,0,10,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250692⟩, step250693⟩, True.intro⟩, True.intro⟩, step250694⟩, True.intro⟩, step250695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163646 : Forces 13 101 11 [5,1,0,0,0,4,10,3,0,8,7,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step163647 : Forces 13 101 11 [5,1,0,0,0,4,0,3,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97687 : Forces 13 101 10 [5,1,0,0,0,4,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step163642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163643⟩, step163644⟩, step163645⟩, True.intro⟩, step163646⟩, True.intro⟩, step163647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47705 : Forces 13 101 9 [5,1,0,0,0,4,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97687
  decide +kernel

theorem step20816 : Forces 13 101 8 [5,1,0,0,0,4,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step47699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47700⟩, step47701⟩, step47702⟩, True.intro⟩, step47703⟩, True.intro⟩, step47704⟩, step47705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9266 : Forces 13 101 7 [5,1,0,0,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step20809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20810⟩, step20811⟩, step20812⟩, True.intro⟩, step20813⟩, True.intro⟩, step20814⟩, step20815⟩, step20816⟩, True.intro⟩
  decide +kernel

theorem step3502 : Forces 13 101 6 [5,1,0,0,0,4,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step9266
  decide +kernel

theorem step3503 : Forces 13 101 6 [0,1,5,0,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 10002 [(335,p 0x1965931282649cc45118830c410d),(104,p 0x1965931282649cc44d1883084109),(335,p 0x1965931282649cc44d1083084109),(105,p 0x1965931282241cc44d1083084109),(167,p 0x1965525282241cc34d1083084109),(126,p 0xcb2992941120e61a6884187),(334,p 0x32ca64a504483986884207),(42,p 0xc94a505),(188,p 0x18b585),(42,p 0x5),(3222,p 0x3)] ?_
  decide +kernel

theorem step3504 : Forces 13 101 6 [0,1,0,5,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(268,p 0x1965931283251cc44829068a310b),(17,p 0x1965931282649cc44729068a310b),(453,p 0x1965931282649cc44729058a310b),(17,p 0x1965931282241cc3c629058a310b),(470,p 0x1965525282241cc3462904883109),(25,p 0x64c52841ce2c52904883105),(59,p 0xc98a505),(4178,p 0x3)] ?_
  decide +kernel

theorem step3505 : Forces 13 101 6 [0,1,0,0,5,4,0,3,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965931282649cc20e51e58a310b),(834,p 0xcb299294111ce6163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step3506 : Forces 13 101 6 [0,1,0,0,0,4,5,3,0,0,0,2] [] Required := by
  refine priced 10000 [(86,p 0x19659312818938c498ca68903111),(29,p 0x19659312818938c4989a68903111),(86,p 0x19659312818938c49899e78e310f),(891,p 0xcb2c92940949c79a4883109),(431,p 0x6594c94a06963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step3507 : Forces 13 101 6 [0,1,0,0,0,4,0,3,5,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0x1964c524629054939899e68c310b),(217,p 0x1964c52452904c939879a58a3109),(218,p 0x1964c52452904c939879a4883109),(434,p 0xcb262924c73987964883107),(1305,p 0x16b585),(2174,p 0x3)] ?_
  decide +kernel

theorem step3508 : Forces 13 101 6 [0,1,0,0,0,4,0,3,0,5,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625054a3988a268c310d),(714,p 0x19316a2e525044839869a4883107),(715,p 0x19316a2a4a504483986963863107),(357,p 0x18b585)] ?_
  decide +kernel

theorem step3509 : Forces 13 101 6 [0,1,0,0,0,4,0,3,0,0,5,2] [] Required := by
  refine priced 10003 [(355,p 0xcb262505493988a268c310b),(178,p 0xcb262504c939889a68c3109),(355,p 0xcb262504c839889a4883109),(59,p 0xcaa4a5044839879a4883107),(236,p 0xca64a504483986964883107),(237,p 0xca64a504483986923863107),(2249,p 0x5)] ?_
  decide +kernel

theorem step1107 : Forces 13 101 5 [0,1,0,0,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step3501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3502⟩, True.intro⟩, step3503⟩, step3504⟩, step3505⟩, True.intro⟩, step3506⟩, True.intro⟩, step3507⟩, step3508⟩, step3509⟩, True.intro⟩
  decide +kernel

theorem step1108 : Forces 13 101 5 [0,1,0,0,0,0,4,3,0,0,0,2] [] Required := by
  refine priced 9999 [(97,p 0x32cb262503127269a258a310b),(419,p 0x32cb262503127228a258a310b),(129,p 0x32cae52502927227964883109),(903,p 0x32ca64a502527227964883107),(33,p 0x64c5285923863105),(32,p 0x64c5285884205),(32,p 0x316b0a5285)] ?_
  decide +kernel

theorem step1109 : Forces 13 101 5 [0,1,0,0,0,0,0,3,4,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0x32c98a48c520aa699e68c310b),(217,p 0x32c98a48a5209a679a58a3109),(218,p 0x32c98a48a5209a679a4883109),(434,p 0x1964c52499e7964883107),(1305,p 0x16b585),(2174,p 0x3)] ?_
  decide +kernel

theorem step3510 : Forces 13 101 6 [0,1,0,0,0,0,0,3,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a689e58a310b),(1,p 0x3262d46494a09a279a4883109),(1,p 0x3262d44c94a089e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step20817 : Forces 13 101 8 [5,1,0,0,0,0,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20818 : Forces 13 101 8 [5,1,7,0,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 80 [(1,p 0xc98b51931282a9a268c41862082902),(1,p 0xc98b51931282a8a268a41852082902),(11,p 0xc98b51529282289a58841842082102),(5,p 0xc98b51525282269a2108),(9,p 0x79a294a),(8,p 0x294a)] ?_
  decide +kernel

theorem step20819 : Forces 13 101 8 [5,1,0,7,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10002 [(273,p 0xc98b51931282eaa2414834618830c2),(55,p 0xc98b51931282a9a2414834618830c2),(273,p 0xc98b51931282a9a241482c518828c2),(109,p 0xc98b51931282a8a239482c518828c2),(438,p 0xc98b51529282289a294824418820c2),(109,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step20820 : Forces 13 101 8 [5,1,0,0,7,0,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(385,p 0xc98b51931282a990629134618828c2),(384,p 0xc98b51931282a890628d2c518828c2),(385,p 0xc98b51525282288c628b1c318818c2),(384,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20821 : Forces 13 101 8 [5,1,0,0,0,7,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(286,p 0xc98b51931282a49cc45134618828c2),(285,p 0xc98b51931282a41cc44d2c518820c2),(572,p 0xc98b51529282241cc34d24418818c2),(571,p 0xc98b51525282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step20822 : Forces 13 101 8 [5,1,0,0,0,0,7,3,0,4,0,2] [] Required := by
  refine priced 9999 [(392,p 0xc98b51931281693934512c518828c2),(392,p 0xc98b5192d2814939344f2c518828c2),(196,p 0xc98b51525281293913cb24418820c2),(196,p 0x19316a12949134b1c318818c2),(393,p 0x19316a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step20823 : Forces 13 101 8 [5,1,0,0,0,0,0,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step20824 : Forces 13 101 8 [5,1,0,0,0,0,0,3,0,4,7,2] [] Required := by
  refine priced 9999 [(789,p 0x32625055144d2c518820c2),(527,p 0x2a525045134b24418818c2),(526,p 0x2269a48e18c4),(263,p 0x226962108),(790,p 0x6962108)] ?_
  decide +kernel

theorem step9267 : Forces 13 101 7 [5,1,0,0,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step20817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20818⟩, step20819⟩, step20820⟩, step20821⟩, step20822⟩, True.intro⟩, step20823⟩, True.intro⟩, step20824⟩, True.intro⟩
  decide +kernel

theorem step3511 : Forces 13 101 6 [5,1,0,0,0,0,0,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step9267
  decide +kernel

theorem step3512 : Forces 13 101 6 [0,1,5,0,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10003 [(50,p 0x19316a3262505d544f1c830c410d),(273,p 0x19316a32625055544f1c830c410d),(50,p 0x19316a32625055344d18830a410b),(249,p 0x19316a32625055344d1883084109),(50,p 0x19316a3262505513cb1483084109),(149,p 0xc98b51525282279e58a4187),(149,p 0x3262d429292279e58a4187),(149,p 0x3262d429292279a5884187),(100,p 0x3262d429292279a4884187),(348,p 0x3262d42929226964884187),(100,p 0xc98b50a4a489a5884207),(49,p 0xc98b5094a489a5884207),(100,p 0x3262d425291e68a5287),(3184,p 0x3)] ?_
  decide +kernel

theorem step3513 : Forces 13 101 6 [0,1,0,5,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(268,p 0x19316a32625065544829068a310b),(17,p 0x19316a3262504d344729068a310b),(453,p 0x19316a3262504d344729058a310b),(17,p 0x19316a3262504513c629058a310b),(470,p 0x19316a2a4a504513462904883109),(25,p 0x3262d444d2c52904883105),(59,p 0x19316a0c6305),(4178,p 0x3)] ?_
  decide +kernel

theorem step3514 : Forces 13 101 6 [0,1,0,0,5,0,0,3,0,4,0,2] [] Required := by
  refine priced 10002 [(75,p 0x19316a32625055320c51e68a310b),(298,p 0x19316a32625055320c51e58a310b),(75,p 0x19316a3262504d320c51e58a310b),(74,p 0x19316a3262504d120c51e58a310b),(299,p 0x19316a3262504d120c51a58a310b),(75,p 0x19316a32525045120c51a58a3107),(149,p 0x19316a2a4a5044f1cc51a3863107),(373,p 0x64c5a8525244f1cc5163863107),(149,p 0x64c5a84a523cf18c5163863107),(75,p 0x19316a0e7385),(3358,p 0x3)] ?_
  decide +kernel

theorem step3515 : Forces 13 101 6 [0,1,0,0,0,5,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625054a3988a268c310d),(714,p 0x19316a2e525044839869a4883107),(715,p 0x19316a2a4a504483986963863107),(357,p 0x18b585)] ?_
  decide +kernel

theorem step3516 : Forces 13 101 6 [0,1,0,0,0,0,5,3,0,4,0,2] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625029272289e58a3109),(588,p 0xc98b51729282279a4883109),(589,p 0x3262d429291e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step3517 : Forces 13 101 6 [0,1,0,0,0,0,0,3,5,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a689e58a310b),(1,p 0xc98b50c5a49a279a4883109),(1,p 0x64c5a889e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3518 : Forces 13 101 6 [0,1,0,0,0,0,0,3,0,4,5,2] [] Required := by
  refine priced 10000 [(588,p 0x64c4a0aa289e58a3109),(588,p 0x5ca4a08a279a4883109),(589,p 0xa4a489e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step1110 : Forces 13 101 5 [0,1,0,0,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step3510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3511⟩, True.intro⟩, step3512⟩, step3513⟩, step3514⟩, step3515⟩, step3516⟩, True.intro⟩, step3517⟩, True.intro⟩, step3518⟩, True.intro⟩
  decide +kernel

theorem step3519 : Forces 13 101 6 [0,1,0,0,0,0,0,3,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e58a310b),(1,p 0x196494a09a279a4883109),(1,p 0x194c94a089e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3520 : Forces 13 101 6 [5,1,0,0,0,0,0,3,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3521 : Forces 13 101 6 [0,1,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3522 : Forces 13 101 6 [0,1,0,5,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb262505d344829068a310b),(117,p 0xcb25a504d13c729058a3109),(118,p 0xcb24a504d13c72905883109),(118,p 0xcb24a504d13c62904883109),(117,p 0xcb24a504513c62904883109),(353,p 0xcae4a504513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3523 : Forces 13 101 6 [0,1,0,0,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504d320c51e58a310b),(834,p 0xca64a5044f18c5163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step3524 : Forces 13 101 6 [0,1,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10003 [(355,p 0xcb262505493988a268c310b),(178,p 0xcb262504c939889a68c3109),(355,p 0xcb262504c839889a4883109),(59,p 0xcaa4a5044839879a4883107),(236,p 0xca64a504483986964883107),(237,p 0xca64a504483986923863107),(2249,p 0x5)] ?_
  decide +kernel

theorem step3525 : Forces 13 101 6 [0,1,0,0,0,0,5,3,0,0,4,2] [] Required := by
  refine priced 9999 [(70,p 0xcb26250312732aa6890310f),(261,p 0xcb262503127268a258a310b),(255,p 0xcb2625025272689e58a310b),(376,p 0xcaa4a502527226964883109),(611,p 0x65325281e6963863107),(38,p 0x314a1e5963863105),(3516,p 0x3)] ?_
  decide +kernel

theorem step3526 : Forces 13 101 6 [0,1,0,0,0,0,0,3,5,0,4,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a48c520aa699e68c310b),(217,p 0xc98a48a5209a679a58a3109),(218,p 0xc98a48a5209a679a4883109),(434,p 0x64c52499e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step3527 : Forces 13 101 6 [0,1,0,0,0,0,0,3,0,5,4,2] [] Required := by
  refine priced 10000 [(588,p 0x64c4a0aa289e58a3109),(588,p 0x5ca4a08a279a4883109),(589,p 0xa4a489e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step1111 : Forces 13 101 5 [0,1,0,0,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step3519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3520⟩, True.intro⟩, step3521⟩, step3522⟩, step3523⟩, step3524⟩, step3525⟩, True.intro⟩, step3526⟩, step3527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1112 : Forces 13 101 5 [0,1,0,0,0,0,0,0,3,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6593149329a689e58a310b),(1,p 0x6593149269a279a4883109),(1,p 0x19314a2689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9268 : Forces 13 101 7 [4,1,0,0,0,0,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step9269 : Forces 13 101 7 [4,1,6,0,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(625,p 0x1964c524aa699e68a41852082902),(208,p 0x1964c524aa699e68a41852082102),(417,p 0x1964c524aa689e58841842082102),(208,p 0x64a52899e79a2108),(209,p 0x64a52899e69a2108),(208,p 0x64a52889e69a2108),(625,p 0x19294a2279a294a)] ?_
  decide +kernel

theorem step9270 : Forces 13 101 7 [4,1,0,6,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0x1964c524baa99e39482c518828c2),(588,p 0x1964c524ba699e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
