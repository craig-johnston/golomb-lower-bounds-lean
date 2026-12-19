import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4004 : Forces 13 101 6 [3,0,0,0,0,1,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step10054 : Forces 13 101 7 [3,5,0,0,0,1,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10055 : Forces 13 101 7 [3,5,6,0,0,1,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2c98941324e62268c41862082102),(834,p 0x32ca64a504483986922106)] ?_
  decide +kernel

theorem step10056 : Forces 13 101 7 [3,5,0,6,0,1,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(625,p 0xcb2c98941528e622414834618820c2),(208,p 0xcb2c94941120e61a314824418820c2),(417,p 0xcb2a92941120e61a314824418820c2),(2083,p 0x5ad6)] ?_
  decide +kernel

theorem step10057 : Forces 13 101 7 [3,5,0,0,6,1,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0xcb2c98941528e612729134618830c2),(132,p 0xcb2c94941120e610728d24318818c2),(395,p 0xcb2a94941120e610728d24318818c2),(526,p 0x195494a448e18c4),(263,p 0x65525290e18c4),(526,p 0x325294)] ?_
  decide +kernel

theorem step10058 : Forces 13 101 7 [3,5,0,0,0,1,6,4,0,0,0,2] [] Required := by
  refine priced 9997 [(133,p 0xcb2c98940c49c624c55344818840c2),(267,p 0xcb2c94940a49c524c44d24418820c2),(400,p 0x6596494a04a4e3cd24418820c2),(267,p 0x6595494a04a4e3cd24418820c2),(666,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step10059 : Forces 13 101 7 [3,5,0,0,0,1,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step21416 : Forces 13 101 8 [3,5,0,0,0,1,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21417 : Forces 13 101 8 [3,5,7,0,0,1,0,4,0,6,0,2] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941528e62278c41862083102),(666,p 0x19316a2a4a504483986922106),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step21418 : Forces 13 101 8 [3,5,0,7,0,1,0,4,0,6,0,2] [] Required := by
  refine priced 10004 [(270,p 0x64c5a8c98941930e62241483c618830c2),(271,p 0x64c5a8c98941528e622414834618830c2),(540,p 0x64c5a8a94941120e61a314824418820c2),(2433,p 0x5ad6)] ?_
  decide +kernel

theorem step21419 : Forces 13 101 8 [3,5,0,0,7,1,0,4,0,6,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step21420 : Forces 13 101 8 [3,5,0,0,0,1,7,4,0,6,0,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step21421 : Forces 13 101 8 [3,5,0,0,0,1,0,4,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165530 : Forces 13 101 11 [3,5,0,0,0,1,0,4,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165531 : Forces 13 101 11 [3,5,10,0,0,1,0,4,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step252822 : Forces 13 101 12 [3,5,0,10,0,1,0,4,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252823 : Forces 13 101 12 [3,5,11,10,0,1,0,4,0,6,7,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step252824 : Forces 13 101 12 [3,5,0,10,11,1,0,4,0,6,7,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step252825 : Forces 13 101 12 [3,5,0,10,0,1,11,4,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step252826 : Forces 13 101 12 [3,5,0,10,0,1,0,4,11,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step165532 : Forces 13 101 11 [3,5,0,10,0,1,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step252822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252823⟩, True.intro⟩, step252824⟩, True.intro⟩, step252825⟩, True.intro⟩, step252826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348844 : Forces 13 101 13 [3,5,0,0,10,1,0,4,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step432048 : Forces 13 101 15 [3,5,12,0,10,1,0,4,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step449250 : Forces 13 101 17 [3,5,12,14,10,1,0,4,0,6,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449251 : Forces 13 101 17 [3,5,12,14,10,1,16,4,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step449252 : Forces 13 101 17 [3,5,12,14,10,1,0,4,16,6,7,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step444491 : Forces 13 101 16 [3,5,12,14,10,1,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step449250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449251⟩, True.intro⟩, step449252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432049 : Forces 13 101 15 [3,5,12,14,10,1,0,4,0,6,7,2] [] Required := by
  refine advance 9 12 ?_ step444491
  decide +kernel

theorem step432050 : Forces 13 101 15 [3,5,12,0,10,1,14,4,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432051 : Forces 13 101 15 [3,5,12,0,10,1,0,4,14,6,7,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step403778 : Forces 13 101 14 [3,5,12,0,10,1,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step432048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432049⟩, True.intro⟩, True.intro⟩, step432050⟩, True.intro⟩, step432051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348845 : Forces 13 101 13 [3,5,12,0,10,1,0,4,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step403778
  decide +kernel

theorem step348846 : Forces 13 101 13 [3,5,0,12,10,1,0,4,0,6,7,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step348847 : Forces 13 101 13 [3,5,0,0,10,1,12,4,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step348848 : Forces 13 101 13 [3,5,0,0,10,1,0,4,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step252827 : Forces 13 101 12 [3,5,0,0,10,1,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step348844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348845⟩, step348846⟩, True.intro⟩, True.intro⟩, step348847⟩, True.intro⟩, step348848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165533 : Forces 13 101 11 [3,5,0,0,10,1,0,4,0,6,7,2] [] Required := by
  refine advance 4 6 ?_ step252827
  decide +kernel

theorem step165534 : Forces 13 101 11 [3,5,0,0,0,1,10,4,0,6,7,2] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step165535 : Forces 13 101 11 [3,5,0,0,0,1,0,4,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99429 : Forces 13 101 10 [3,5,0,0,0,1,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step165530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165531⟩, step165532⟩, step165533⟩, True.intro⟩, step165534⟩, True.intro⟩, step165535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48788 : Forces 13 101 9 [3,5,0,0,0,1,0,4,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step99429
  decide +kernel

theorem step21422 : Forces 13 101 8 [3,5,0,0,0,1,0,4,0,6,7,2] [] Required := by
  refine advance 0 2 ?_ step48788
  decide +kernel

theorem step10060 : Forces 13 101 7 [3,5,0,0,0,1,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step21416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21417⟩, step21418⟩, step21419⟩, True.intro⟩, step21420⟩, True.intro⟩, step21421⟩, True.intro⟩, step21422⟩, True.intro⟩
  decide +kernel

theorem step10061 : Forces 13 101 7 [3,5,0,0,0,1,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step4005 : Forces 13 101 6 [3,5,0,0,0,1,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step10054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10055⟩, step10056⟩, step10057⟩, True.intro⟩, step10058⟩, True.intro⟩, step10059⟩, step10060⟩, step10061⟩, True.intro⟩
  decide +kernel

theorem step4006 : Forces 13 101 6 [3,0,5,0,0,1,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(278,p 0x1965931282649cc44d18831a3082),(555,p 0x1965931282649cc44d1883162082),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step4007 : Forces 13 101 6 [3,0,0,5,0,1,0,4,0,0,0,2] [] Required := by
  refine priced 10002 [(361,p 0x1965931282a51cc44829069a3082),(302,p 0x1965931282a51cc4472906922082),(60,p 0x1965931282649cc3c62904922082),(482,p 0x1965525282241cc3462904922082),(241,p 0x19294a0a1082),(843,p 0xb5ac1084)] ?_
  decide +kernel

theorem step4008 : Forces 13 101 6 [3,0,0,0,5,1,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(170,p 0x1965931283251cc28e52279a3082),(512,p 0x1965931282a51cc24e52269a3082),(57,p 0x1965931282649cc20e51a58e1882),(56,p 0x195494a438a1082),(1307,p 0x64a52838a1082),(114,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step4009 : Forces 13 101 6 [3,0,0,0,0,1,5,4,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step4010 : Forces 13 101 6 [3,0,0,0,0,1,0,4,5,0,0,2] [] Required := by
  refine priced 9998 [(194,p 0x1964c524629054939899e69a3082),(48,p 0x1964c524629054939899e6962882),(193,p 0x1964c524629054939899a6962882),(130,p 0x1964c524629054939899a5922082),(161,p 0x1964c52462904c939899a5922082),(322,p 0x1964c52462904c939889a5922082),(81,p 0x62d61ce71238e1882),(645,p 0x316b1238a1082),(81,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step4011 : Forces 13 101 6 [3,0,0,0,0,1,0,4,0,5,0,2] [] Required := by
  refine priced 4 [(1,p 0x19316a2a525044839869a48e1882)] ?_
  decide +kernel

theorem step10062 : Forces 13 101 7 [3,0,0,0,0,1,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step48789 : Forces 13 101 9 [3,6,0,0,0,1,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165536 : Forces 13 101 11 [3,6,8,0,0,1,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165537 : Forces 13 101 11 [3,6,8,10,0,1,0,4,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0x1964c4a099273111ca40c51862883142),(541,p 0x65931282649cc4462903146),(270,p 0x32a92941120e61a3148),(541,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step165538 : Forces 13 101 11 [3,6,8,0,10,1,0,4,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x1964c4a0992730839478c41862083102),(610,p 0x1964c4a0992730839468c41862082102),(731,p 0xca64a504483982108),(122,p 0x5294)] ?_
  decide +kernel

theorem step165539 : Forces 13 101 11 [3,6,8,0,0,1,10,4,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step165540 : Forces 13 101 11 [3,6,8,0,0,1,0,4,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step165541 : Forces 13 101 11 [3,6,8,0,0,1,0,4,0,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step99430 : Forces 13 101 10 [3,6,8,0,0,1,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step165536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165537⟩, step165538⟩, True.intro⟩, step165539⟩, True.intro⟩, step165540⟩, step165541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48790 : Forces 13 101 9 [3,6,8,0,0,1,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step99430
  decide +kernel

theorem step165542 : Forces 13 101 11 [3,6,0,8,0,1,0,4,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252828 : Forces 13 101 12 [3,6,10,8,0,1,0,4,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step252829 : Forces 13 101 12 [3,6,10,8,11,1,0,4,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step252830 : Forces 13 101 12 [3,6,10,8,0,1,11,4,0,0,5,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step252831 : Forces 13 101 12 [3,6,10,8,0,1,0,4,11,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0xc98a48c520a94731320a40e51862883142),(833,p 0x32629231482649cc4462903146),(167,p 0xc94a49324e61a3148)] ?_
  decide +kernel

theorem step252832 : Forces 13 101 12 [3,6,10,8,0,1,0,4,0,11,5,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step165543 : Forces 13 101 11 [3,6,10,8,0,1,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step252828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step252829⟩, True.intro⟩, step252830⟩, True.intro⟩, step252831⟩, step252832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165544 : Forces 13 101 11 [3,6,0,8,10,1,0,4,0,0,5,2] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step165545 : Forces 13 101 11 [3,6,0,8,0,1,10,4,0,0,5,2] [] Required := by
  refine priced 9999 [(119,p 0x1964c4a0624e312626414844718830c2),(357,p 0x1964c4a0624e31262641483c618830c2),(238,p 0x65325281a294824318818c2),(476,p 0x194c94a0314a24318818c2),(239,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step165546 : Forces 13 101 11 [3,6,0,8,0,1,0,4,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step252833 : Forces 13 101 12 [3,6,0,8,0,1,0,4,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252834 : Forces 13 101 12 [3,6,11,8,0,1,0,4,0,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step252835 : Forces 13 101 12 [3,6,0,8,11,1,0,4,0,10,5,2] [] Required := by
  refine priced 50 [(3,p 0x64c4a0992730839441c834618830c2),(2,p 0x64c4a0992730839441c82c418820c2)] ?_
  decide +kernel

theorem step252836 : Forces 13 101 12 [3,6,0,8,0,1,11,4,0,10,5,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step252837 : Forces 13 101 12 [3,6,0,8,0,1,0,4,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step165547 : Forces 13 101 11 [3,6,0,8,0,1,0,4,0,10,5,2] [] Required := by
  refine splitGap ?_ step252833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252834⟩, True.intro⟩, step252835⟩, True.intro⟩, step252836⟩, True.intro⟩, step252837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99431 : Forces 13 101 10 [3,6,0,8,0,1,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step165542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165543⟩, True.intro⟩, step165544⟩, True.intro⟩, step165545⟩, True.intro⟩, step165546⟩, step165547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48791 : Forces 13 101 9 [3,6,0,8,0,1,0,4,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step99431
  decide +kernel

theorem step48792 : Forces 13 101 9 [3,6,0,0,8,1,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step48793 : Forces 13 101 9 [3,6,0,0,0,1,8,4,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step48794 : Forces 13 101 9 [3,6,0,0,0,1,0,4,8,0,5,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step165548 : Forces 13 101 11 [3,6,0,0,0,1,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step252838 : Forces 13 101 12 [3,6,10,0,0,1,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step252839 : Forces 13 101 12 [3,6,10,11,0,1,0,4,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step432052 : Forces 13 101 15 [3,6,10,0,11,1,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step450497 : Forces 13 101 18 [3,6,10,14,11,1,0,4,0,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450498 : Forces 13 101 18 [3,6,10,14,11,1,17,4,0,8,5,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step450499 : Forces 13 101 18 [3,6,10,14,11,1,0,4,17,8,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step449253 : Forces 13 101 17 [3,6,10,14,11,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step450497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450498⟩, True.intro⟩, step450499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444492 : Forces 13 101 16 [3,6,10,14,11,1,0,4,0,8,5,2] [] Required := by
  refine advance 1 3 ?_ step449253
  decide +kernel

theorem step432053 : Forces 13 101 15 [3,6,10,14,11,1,0,4,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444492
  decide +kernel

theorem step432054 : Forces 13 101 15 [3,6,10,0,11,1,14,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432055 : Forces 13 101 15 [3,6,10,0,11,1,0,4,14,8,5,2] [] Required := by
  refine priced 10003 [(1071,p 0x990730839468c41842082102),(358,p 0x2641cc20e51a2106)] ?_
  decide +kernel

theorem step403779 : Forces 13 101 14 [3,6,10,0,11,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step432052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432053⟩, True.intro⟩, True.intro⟩, step432054⟩, True.intro⟩, step432055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348849 : Forces 13 101 13 [3,6,10,0,11,1,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step403779
  decide +kernel

theorem step252840 : Forces 13 101 12 [3,6,10,0,11,1,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step348849
  decide +kernel

theorem step252841 : Forces 13 101 12 [3,6,10,0,0,1,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step252842 : Forces 13 101 12 [3,6,10,0,0,1,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step165549 : Forces 13 101 11 [3,6,10,0,0,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step252838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252839⟩, step252840⟩, True.intro⟩, step252841⟩, True.intro⟩, step252842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252843 : Forces 13 101 12 [3,6,0,10,0,1,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252844 : Forces 13 101 12 [3,6,11,10,0,1,0,4,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step432056 : Forces 13 101 15 [3,6,0,10,11,1,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step432057 : Forces 13 101 15 [3,6,14,10,11,1,0,4,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step432058 : Forces 13 101 15 [3,6,0,10,11,1,14,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432059 : Forces 13 101 15 [3,6,0,10,11,1,0,4,14,8,5,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step403780 : Forces 13 101 14 [3,6,0,10,11,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step432056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432058⟩, True.intro⟩, step432059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348850 : Forces 13 101 13 [3,6,0,10,11,1,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step403780
  decide +kernel

theorem step252845 : Forces 13 101 12 [3,6,0,10,11,1,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step348850
  decide +kernel

theorem step252846 : Forces 13 101 12 [3,6,0,10,0,1,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step252847 : Forces 13 101 12 [3,6,0,10,0,1,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step165550 : Forces 13 101 11 [3,6,0,10,0,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step252843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252844⟩, True.intro⟩, step252845⟩, True.intro⟩, step252846⟩, True.intro⟩, step252847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348851 : Forces 13 101 13 [3,6,0,0,10,1,0,4,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step432060 : Forces 13 101 15 [3,6,12,0,10,1,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step449254 : Forces 13 101 17 [3,6,12,14,10,1,0,4,0,8,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step449255 : Forces 13 101 17 [3,6,12,14,10,1,16,4,0,8,5,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step449256 : Forces 13 101 17 [3,6,12,14,10,1,0,4,16,8,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step444493 : Forces 13 101 16 [3,6,12,14,10,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step449254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449255⟩, True.intro⟩, step449256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432061 : Forces 13 101 15 [3,6,12,14,10,1,0,4,0,8,5,2] [] Required := by
  refine advance 9 12 ?_ step444493
  decide +kernel

theorem step432062 : Forces 13 101 15 [3,6,12,0,10,1,14,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432063 : Forces 13 101 15 [3,6,12,0,10,1,0,4,14,8,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step403781 : Forces 13 101 14 [3,6,12,0,10,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step432060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432061⟩, True.intro⟩, True.intro⟩, step432062⟩, True.intro⟩, step432063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348852 : Forces 13 101 13 [3,6,12,0,10,1,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step403781
  decide +kernel

theorem step432064 : Forces 13 101 15 [3,6,0,12,10,1,0,4,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step432065 : Forces 13 101 15 [3,6,14,12,10,1,0,4,0,8,5,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step432066 : Forces 13 101 15 [3,6,0,12,10,1,14,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step432067 : Forces 13 101 15 [3,6,0,12,10,1,0,4,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step403782 : Forces 13 101 14 [3,6,0,12,10,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step432064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432066⟩, True.intro⟩, step432067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348853 : Forces 13 101 13 [3,6,0,12,10,1,0,4,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step403782
  decide +kernel

theorem step348854 : Forces 13 101 13 [3,6,0,0,10,1,12,4,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step348855 : Forces 13 101 13 [3,6,0,0,10,1,0,4,12,8,5,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step252848 : Forces 13 101 12 [3,6,0,0,10,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step348851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348852⟩, step348853⟩, True.intro⟩, True.intro⟩, step348854⟩, True.intro⟩, step348855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165551 : Forces 13 101 11 [3,6,0,0,10,1,0,4,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step252848
  decide +kernel

theorem step165552 : Forces 13 101 11 [3,6,0,0,0,1,10,4,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step165553 : Forces 13 101 11 [3,6,0,0,0,1,0,4,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99432 : Forces 13 101 10 [3,6,0,0,0,1,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step165548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165549⟩, step165550⟩, step165551⟩, True.intro⟩, step165552⟩, True.intro⟩, step165553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48795 : Forces 13 101 9 [3,6,0,0,0,1,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step99432
  decide +kernel

theorem step21423 : Forces 13 101 8 [3,6,0,0,0,1,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step48789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48790⟩, step48791⟩, step48792⟩, True.intro⟩, step48793⟩, True.intro⟩, step48794⟩, step48795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10063 : Forces 13 101 7 [3,6,0,0,0,1,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21423
  decide +kernel

theorem step10064 : Forces 13 101 7 [3,0,6,0,0,1,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step10065 : Forces 13 101 7 [3,0,0,6,0,1,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc4482906922082),(555,p 0x65931282649cc4472906922082),(556,p 0x65525282241cc3462904922082),(278,p 0x294a0a1082),(1111,p 0x1084)] ?_
  decide +kernel

theorem step10066 : Forces 13 101 7 [3,0,0,0,6,1,0,4,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step10067 : Forces 13 101 7 [3,0,0,0,0,1,6,4,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step10068 : Forces 13 101 7 [3,0,0,0,0,1,0,4,6,0,5,2] [] Required := by
  refine priced 9999 [(180,p 0x64c524629064c3989a279a3082),(90,p 0x64c52462904c93989a269a3082),(721,p 0x64c52462904c939889a6922082),(270,p 0x1238a1082),(541,p 0x38a1082)] ?_
  decide +kernel

theorem step10069 : Forces 13 101 7 [3,0,0,0,0,1,0,4,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x3262504c939889a6922082),(2,p 0x2a4a5044839869a48e1882),(2,p 0x1084)] ?_
  decide +kernel

theorem step4012 : Forces 13 101 6 [3,0,0,0,0,1,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step10062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10063⟩, step10064⟩, step10065⟩, step10066⟩, True.intro⟩, step10067⟩, True.intro⟩, step10068⟩, step10069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1398 : Forces 13 101 5 [3,0,0,0,0,1,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step4004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4005⟩, step4006⟩, step4007⟩, step4008⟩, True.intro⟩, step4009⟩, True.intro⟩, step4010⟩, step4011⟩, step4012⟩, True.intro⟩
  decide +kernel

theorem step4013 : Forces 13 101 6 [3,0,0,0,0,1,0,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939889e5962882),(1,p 0x32c98a4934c839879a4922082),(1,p 0xc98a51344739869638e1882)] ?_
  decide +kernel

theorem step10070 : Forces 13 101 7 [3,5,0,0,0,1,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10071 : Forces 13 101 7 [3,5,6,0,0,1,0,0,4,0,0,2] [] Required := by
  refine priced 9 [(1,p 0xcb2629255324e61e68c41842082102),(1,p 0xcaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10072 : Forces 13 101 7 [3,5,0,6,0,1,0,0,4,0,0,2] [] Required := by
  refine priced 9997 [(102,p 0xcb2629265528e626414834618830c2),(204,p 0xcb2629265528e622394834618830c2),(102,p 0xcb2629265528e622394834618820c2),(204,p 0xcb2629265324e61e394834418820c2),(612,p 0xcb262924d320e61e314824418820c2),(1429,p 0x5ad6)] ?_
  decide +kernel

theorem step10073 : Forces 13 101 7 [3,5,0,0,6,1,0,0,4,0,0,2] [] Required := by
  refine priced 33 [(2,p 0xcb2629265528e612728f34618830c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0xcb25a924cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step10074 : Forces 13 101 7 [3,5,0,0,0,1,6,0,4,0,0,2] [] Required := by
  refine priced 25 [(1,p 0xcb2629254941c4a0c4cf34418820c2),(1,p 0xcb262924c941c4a0c3cd24418820c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0xcb262924c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step10075 : Forces 13 101 7 [3,5,0,0,0,1,0,6,4,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step10076 : Forces 13 101 7 [3,5,0,0,0,1,0,0,4,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step10077 : Forces 13 101 7 [3,5,0,0,0,1,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step4014 : Forces 13 101 6 [3,5,0,0,0,1,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step10070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10071⟩, step10072⟩, step10073⟩, True.intro⟩, step10074⟩, step10075⟩, True.intro⟩, step10076⟩, step10077⟩, True.intro⟩
  decide +kernel

theorem step4015 : Forces 13 101 6 [3,0,5,0,0,1,0,0,4,0,0,2] [] Required := by
  refine priced 16 [(2,p 0x1964c524aa649cc3cd1883122082),(1,p 0x1954a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step4016 : Forces 13 101 6 [3,0,0,5,0,1,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4017 : Forces 13 101 6 [3,0,0,0,5,1,0,0,4,0,0,2] [] Required := by
  refine priced 4999 [(360,p 0x1964c524caa51cc24e51e69a3082),(106,p 0x1964c52499e39cc1ce51a38e1882),(32,p 0x65931492678e730739438e1882),(21,p 0x65931492678e730739438e1082),(32,p 0x64a52878e730739438e1082),(53,p 0x3252943c739838e1082)] ?_
  decide +kernel

theorem step4018 : Forces 13 101 6 [3,0,0,0,0,1,5,0,4,0,0,2] [] Required := by
  refine priced 9998 [(156,p 0x1964c524c98838c418aa279e3882),(313,p 0x1964c524a92838941879e5922082),(156,p 0x1964c524a92838941879e4922082),(625,p 0x1964c524992838941879a4922082),(469,p 0xc94a50529438a1082),(312,p 0x18b58529438a1082)] ?_
  decide +kernel

theorem step4019 : Forces 13 101 6 [3,0,0,0,0,1,0,5,4,0,0,2] [] Required := by
  refine priced 9998 [(194,p 0x1964c524629054939899e69a3082),(48,p 0x1964c524629054939899e6962882),(193,p 0x1964c524629054939899a6962882),(130,p 0x1964c524629054939899a5922082),(161,p 0x1964c52462904c939899a5922082),(322,p 0x1964c52462904c939889a5922082),(81,p 0x62d61ce71238e1882),(645,p 0x316b1238a1082),(81,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step4020 : Forces 13 101 6 [3,0,0,0,0,1,0,0,4,5,0,2] [] Required := by
  refine priced 10001 [(263,p 0x19316a18b49954a39899e69a3082),(461,p 0x19316a18b49554939879a4922082),(460,p 0x19316a18b49544739879a4922082),(132,p 0x19316a18b49544739879a48e1882),(131,p 0x19316a18b4933c739879a38e1882),(132,p 0x19316a18b4933c739879238e1882)] ?_
  decide +kernel

theorem step10078 : Forces 13 101 7 [3,0,0,0,0,1,0,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step48796 : Forces 13 101 9 [3,6,0,0,0,1,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165554 : Forces 13 101 11 [3,6,8,0,0,1,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step165555 : Forces 13 101 11 [3,6,8,10,0,1,0,0,4,0,5,2] [] Required := by
  refine priced 10002 [(392,p 0x1931493299273111ca40c51862883142),(588,p 0x32629255324e61e3148),(393,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step348856 : Forces 13 101 13 [3,6,8,0,10,1,0,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348857 : Forces 13 101 13 [3,6,8,12,10,1,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step444494 : Forces 13 101 16 [3,6,8,0,10,1,12,0,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444495 : Forces 13 101 16 [3,6,8,15,10,1,12,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step449257 : Forces 13 101 17 [3,6,8,0,10,1,12,15,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449258 : Forces 13 101 17 [3,6,8,16,10,1,12,15,4,0,5,2] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step449259 : Forces 13 101 17 [3,6,8,0,10,1,12,15,4,16,5,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step444496 : Forces 13 101 16 [3,6,8,0,10,1,12,15,4,0,5,2] [] Required := by
  refine splitGap ?_ step449257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449260 : Forces 13 101 17 [3,6,8,0,10,1,12,0,4,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step449261 : Forces 13 101 17 [3,6,8,16,10,1,12,0,4,15,5,2] [] Required := by
  refine collision 3 5 8 12 26 ?_
  decide +kernel

theorem step449262 : Forces 13 101 17 [3,6,8,0,10,1,12,16,4,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step444497 : Forces 13 101 16 [3,6,8,0,10,1,12,0,4,15,5,2] [] Required := by
  refine splitGap ?_ step449260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432068 : Forces 13 101 15 [3,6,8,0,10,1,12,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step444494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444496⟩, True.intro⟩, step444497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403783 : Forces 13 101 14 [3,6,8,0,10,1,12,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step432068
  decide +kernel

theorem step348858 : Forces 13 101 13 [3,6,8,0,10,1,12,0,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step403783
  decide +kernel

theorem step348859 : Forces 13 101 13 [3,6,8,0,10,1,0,12,4,0,5,2] [] Required := by
  refine priced 9999 [(333,p 0xc98a48c520a94730939478c41862083102),(667,p 0xc98a48c520992730839468c41842082102),(333,p 0x52943c73982108)] ?_
  decide +kernel

theorem step348860 : Forces 13 101 13 [3,6,8,0,10,1,0,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step252849 : Forces 13 101 12 [3,6,8,0,10,1,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step348856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348857⟩, True.intro⟩, True.intro⟩, step348858⟩, step348859⟩, True.intro⟩, step348860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165556 : Forces 13 101 11 [3,6,8,0,10,1,0,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step252849
  decide +kernel

theorem step165557 : Forces 13 101 11 [3,6,8,0,0,1,10,0,4,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step165558 : Forces 13 101 11 [3,6,8,0,0,1,0,10,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step165559 : Forces 13 101 11 [3,6,8,0,0,1,0,0,4,10,5,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step99433 : Forces 13 101 10 [3,6,8,0,0,1,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step165554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165555⟩, step165556⟩, True.intro⟩, step165557⟩, step165558⟩, True.intro⟩, step165559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48797 : Forces 13 101 9 [3,6,8,0,0,1,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step99433
  decide +kernel

theorem step48798 : Forces 13 101 9 [3,6,0,8,0,1,0,0,4,0,5,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48799 : Forces 13 101 9 [3,6,0,0,8,1,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step48800 : Forces 13 101 9 [3,6,0,0,0,1,8,0,4,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step48801 : Forces 13 101 9 [3,6,0,0,0,1,0,8,4,0,5,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48802 : Forces 13 101 9 [3,6,0,0,0,1,0,0,4,8,5,2] [] Required := by
  refine priced 40 [(3,p 0xca649cc3cd24418820c2),(1,p 0x9a641cc3cd24418820c2),(4,p 0x99e39cc3cd24318818c2)] ?_
  decide +kernel

theorem step21424 : Forces 13 101 8 [3,6,0,0,0,1,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step48796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48797⟩, step48798⟩, step48799⟩, True.intro⟩, step48800⟩, step48801⟩, True.intro⟩, step48802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10079 : Forces 13 101 7 [3,6,0,0,0,1,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21424
  decide +kernel

theorem step10080 : Forces 13 101 7 [3,0,6,0,0,1,0,0,4,0,5,2] [] Required := by
  refine priced 9998 [(345,p 0x64c524ca649cc4cf1883122082),(689,p 0x64c524aa649cc3cd1883122082),(345,p 0x64c5249a241cc3cd10830e1882),(2414,p 0x1084)] ?_
  decide +kernel

theorem step10081 : Forces 13 101 7 [3,0,0,6,0,1,0,0,4,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step10082 : Forces 13 101 7 [3,0,0,0,6,1,0,0,4,0,5,2] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step10083 : Forces 13 101 7 [3,0,0,0,0,1,6,0,4,0,5,2] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step10084 : Forces 13 101 7 [3,0,0,0,0,1,0,6,4,0,5,2] [] Required := by
  refine priced 9999 [(180,p 0x64c524629064c3989a279a3082),(90,p 0x64c52462904c93989a269a3082),(721,p 0x64c52462904c939889a6922082),(270,p 0x1238a1082),(541,p 0x38a1082)] ?_
  decide +kernel

theorem step10085 : Forces 13 101 7 [3,0,0,0,0,1,0,0,4,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step4021 : Forces 13 101 6 [3,0,0,0,0,1,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step10078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10079⟩, step10080⟩, step10081⟩, step10082⟩, True.intro⟩, step10083⟩, step10084⟩, True.intro⟩, step10085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1399 : Forces 13 101 5 [3,0,0,0,0,1,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step4013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4014⟩, step4015⟩, step4016⟩, step4017⟩, True.intro⟩, step4018⟩, step4019⟩, True.intro⟩, step4020⟩, step4021⟩, True.intro⟩
  decide +kernel

theorem step1400 : Forces 13 101 5 [3,0,0,0,0,1,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(667,p 0x3262d465544839879a4922082),(666,p 0x3262d45d544839879a4921882),(667,p 0x3262d455544839879a48e1882)] ?_
  decide +kernel

theorem step4022 : Forces 13 101 6 [3,0,0,0,0,1,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step21425 : Forces 13 101 8 [3,5,0,0,0,1,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
