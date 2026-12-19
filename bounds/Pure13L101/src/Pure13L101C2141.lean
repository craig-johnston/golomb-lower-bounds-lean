import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3930 : Forces 13 101 6 [2,0,0,0,0,1,0,4,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step9914 : Forces 13 101 7 [2,5,0,0,0,1,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9915 : Forces 13 101 7 [2,5,6,0,0,1,0,4,0,0,0,3] [] Required := by
  refine priced 9999 [(87,p 0xcb2c98941528e62688e41862083102),(174,p 0xcb2c98941528e62278c41862083102),(217,p 0xcb2c98941528e62268c41862083102),(174,p 0xcb2c98941324e62268c41862083102),(44,p 0xcb2a92941120e61a48841842082102),(739,p 0x32caa4a504483986922106),(43,p 0x32aa64a504483986922106),(1565,p 0x5ad6)] ?_
  decide +kernel

theorem step9916 : Forces 13 101 7 [2,5,0,6,0,1,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941528e622414834618830c2),(267,p 0xcb2c98941528e622414834518820c2),(200,p 0xcb2c94941324e61a314824418820c2),(400,p 0xcb2a92941120e61a314824418820c2),(400,p 0x2e5294),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step9917 : Forces 13 101 7 [2,5,0,0,6,1,0,4,0,0,0,3] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9918 : Forces 13 101 7 [2,5,0,0,0,1,6,4,0,0,0,3] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step9919 : Forces 13 101 7 [2,5,0,0,0,1,0,4,6,0,0,3] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step48700 : Forces 13 101 9 [2,5,0,0,0,1,0,4,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48701 : Forces 13 101 9 [2,5,8,0,0,1,0,4,0,6,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98941324e62268c41862083102),(2,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step48702 : Forces 13 101 9 [2,5,0,8,0,1,0,4,0,6,0,3] [] Required := by
  refine priced 9998 [(347,p 0x64c5a8c98941528e622414834618830c2),(139,p 0x64c5a8c98941528e622394824418820c2),(833,p 0x64c5a8b94941120e61e314824418820c2),(70,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step48703 : Forces 13 101 9 [2,5,0,0,8,1,0,4,0,6,0,3] [] Required := by
  refine priced 9997 [(588,p 0x64c5a8c98941528e612728f34618830c2),(588,p 0x64c5a8a94941120e60e728d24318818c2),(589,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step48704 : Forces 13 101 9 [2,5,0,0,0,1,8,4,0,6,0,3] [] Required := by
  refine priced 10003 [(435,p 0x64c5a8c98940c49c624c4d13c618830c2),(435,p 0x19316a2a4a503cd24418820c2),(434,p 0x19316a2a4a5034924318818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step48705 : Forces 13 101 9 [2,5,0,0,0,1,0,4,8,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99324 : Forces 13 101 10 [2,5,0,0,0,1,0,4,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99325 : Forces 13 101 10 [2,5,9,0,0,1,0,4,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step99326 : Forces 13 101 10 [2,5,0,9,0,1,0,4,0,6,8,3] [] Required := by
  refine priced 40 [(1,p 0xc98941528e622414834618830c2),(1,p 0xc98941528e622414834418820c2),(4,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step99327 : Forces 13 101 10 [2,5,0,0,9,1,0,4,0,6,8,3] [] Required := by
  refine priced 10002 [(455,p 0xc98941528e612729134618830c2),(227,p 0xc98941324e610728d34418820c2),(454,p 0xa94941120e60e728d24318818c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step99328 : Forces 13 101 10 [2,5,0,0,0,1,9,4,0,6,8,3] [] Required := by
  refine collision 5 8 9 11 14 ?_
  decide +kernel

theorem step99329 : Forces 13 101 10 [2,5,0,0,0,1,0,4,9,6,8,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48706 : Forces 13 101 9 [2,5,0,0,0,1,0,4,0,6,8,3] [] Required := by
  refine splitGap ?_ step99324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99325⟩, step99326⟩, step99327⟩, True.intro⟩, step99328⟩, True.intro⟩, step99329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21362 : Forces 13 101 8 [2,5,0,0,0,1,0,4,0,6,0,3] [] Required := by
  refine splitGap ?_ step48700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48701⟩, step48702⟩, step48703⟩, True.intro⟩, step48704⟩, True.intro⟩, step48705⟩, True.intro⟩, step48706⟩, True.intro⟩
  decide +kernel

theorem step9920 : Forces 13 101 7 [2,5,0,0,0,1,0,4,0,6,0,3] [] Required := by
  refine advance 0 2 ?_ step21362
  decide +kernel

theorem step48707 : Forces 13 101 9 [2,5,0,0,0,1,0,4,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165374 : Forces 13 101 11 [2,5,8,0,0,1,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165375 : Forces 13 101 11 [2,5,8,10,0,1,0,4,0,0,6,3] [] Required := by
  refine priced 10002 [(556,p 0x1964c4a0992731118a40c51862883142),(277,p 0x32b94941120e61a3148),(1111,p 0xca64a50448398314a)] ?_
  decide +kernel

theorem step165376 : Forces 13 101 11 [2,5,8,0,10,1,0,4,0,0,6,3] [] Required := by
  refine priced 40 [(3,p 0x1964c4a0992730839468c41862083102),(4,p 0xca64a504483982108),(1,p 0xaa64a50)] ?_
  decide +kernel

theorem step165377 : Forces 13 101 11 [2,5,8,0,0,1,10,4,0,0,6,3] [] Required := by
  refine collision 0 3 5 8 15 ?_
  decide +kernel

theorem step165378 : Forces 13 101 11 [2,5,8,0,0,1,0,4,10,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e62268c41842082102)] ?_
  decide +kernel

theorem step252656 : Forces 13 101 12 [2,5,8,0,0,1,0,4,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step252657 : Forces 13 101 12 [2,5,8,11,0,1,0,4,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step252658 : Forces 13 101 12 [2,5,8,0,11,1,0,4,0,10,6,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0992730839468c41862083102),(1,p 0x992941120e6122106),(2,p 0x264a503c73982108)] ?_
  decide +kernel

theorem step252659 : Forces 13 101 12 [2,5,8,0,0,1,11,4,0,10,6,3] [] Required := by
  refine collision 5 8 9 11 16 ?_
  decide +kernel

theorem step252660 : Forces 13 101 12 [2,5,8,0,0,1,0,4,11,10,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step165379 : Forces 13 101 11 [2,5,8,0,0,1,0,4,0,10,6,3] [] Required := by
  refine splitGap ?_ step252656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252657⟩, step252658⟩, True.intro⟩, step252659⟩, True.intro⟩, step252660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99330 : Forces 13 101 10 [2,5,8,0,0,1,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step165374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165375⟩, step165376⟩, True.intro⟩, step165377⟩, True.intro⟩, step165378⟩, step165379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48708 : Forces 13 101 9 [2,5,8,0,0,1,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step99330
  decide +kernel

theorem step165380 : Forces 13 101 11 [2,5,0,8,0,1,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165381 : Forces 13 101 11 [2,5,10,8,0,1,0,4,0,0,6,3] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0a94731120a40c51862883142),(334,p 0x32a94941324e61a3148),(666,p 0x32a94941120e61a3148),(334,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165382 : Forces 13 101 11 [2,5,0,8,10,1,0,4,0,0,6,3] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step165383 : Forces 13 101 11 [2,5,0,8,0,1,10,4,0,0,6,3] [] Required := by
  refine priced 10001 [(976,p 0x1964a4a04a4e252622394824418820c2),(244,p 0x65525281e314824418820c2),(243,p 0x65525281a314824418820c2),(244,p 0x65525281a314824418818c2),(244,p 0x5294)] ?_
  decide +kernel

theorem step165384 : Forces 13 101 11 [2,5,0,8,0,1,0,4,10,0,6,3] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step252661 : Forces 13 101 12 [2,5,0,8,0,1,0,4,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252662 : Forces 13 101 12 [2,5,11,8,0,1,0,4,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step252663 : Forces 13 101 12 [2,5,0,8,11,1,0,4,0,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step252664 : Forces 13 101 12 [2,5,0,8,0,1,11,4,0,10,6,3] [] Required := by
  refine collision 5 8 9 11 16 ?_
  decide +kernel

theorem step252665 : Forces 13 101 12 [2,5,0,8,0,1,0,4,11,10,6,3] [] Required := by
  refine priced 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165385 : Forces 13 101 11 [2,5,0,8,0,1,0,4,0,10,6,3] [] Required := by
  refine splitGap ?_ step252661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252662⟩, True.intro⟩, step252663⟩, True.intro⟩, step252664⟩, True.intro⟩, step252665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99331 : Forces 13 101 10 [2,5,0,8,0,1,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step165380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165381⟩, True.intro⟩, step165382⟩, True.intro⟩, step165383⟩, True.intro⟩, step165384⟩, step165385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48709 : Forces 13 101 9 [2,5,0,8,0,1,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step99331
  decide +kernel

theorem step48710 : Forces 13 101 9 [2,5,0,0,8,1,0,4,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step48711 : Forces 13 101 9 [2,5,0,0,0,1,8,4,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step48712 : Forces 13 101 9 [2,5,0,0,0,1,0,4,8,0,6,3] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step165386 : Forces 13 101 11 [2,5,0,0,0,1,0,4,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165387 : Forces 13 101 11 [2,5,10,0,0,1,0,4,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step252666 : Forces 13 101 12 [2,5,0,10,0,1,0,4,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252667 : Forces 13 101 12 [2,5,11,10,0,1,0,4,0,8,6,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step252668 : Forces 13 101 12 [2,5,0,10,11,1,0,4,0,8,6,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step252669 : Forces 13 101 12 [2,5,0,10,0,1,11,4,0,8,6,3] [] Required := by
  refine priced 10001 [(455,p 0x64c4a04a4e252622394824418820c2),(454,p 0x32525025271e314824418820c2),(2273,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step252670 : Forces 13 101 12 [2,5,0,10,0,1,0,4,11,8,6,3] [] Required := by
  refine priced 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165388 : Forces 13 101 11 [2,5,0,10,0,1,0,4,0,8,6,3] [] Required := by
  refine splitGap ?_ step252666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252667⟩, True.intro⟩, step252668⟩, True.intro⟩, step252669⟩, True.intro⟩, step252670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348710 : Forces 13 101 13 [2,5,0,0,10,1,0,4,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348711 : Forces 13 101 13 [2,5,12,0,10,1,0,4,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348712 : Forces 13 101 13 [2,5,0,12,10,1,0,4,0,8,6,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step348713 : Forces 13 101 13 [2,5,0,0,10,1,12,4,0,8,6,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step348714 : Forces 13 101 13 [2,5,0,0,10,1,0,4,12,8,6,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step252671 : Forces 13 101 12 [2,5,0,0,10,1,0,4,0,8,6,3] [] Required := by
  refine splitGap ?_ step348710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348711⟩, step348712⟩, True.intro⟩, True.intro⟩, step348713⟩, True.intro⟩, step348714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165389 : Forces 13 101 11 [2,5,0,0,10,1,0,4,0,8,6,3] [] Required := by
  refine advance 4 6 ?_ step252671
  decide +kernel

theorem step165390 : Forces 13 101 11 [2,5,0,0,0,1,10,4,0,8,6,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step165391 : Forces 13 101 11 [2,5,0,0,0,1,0,4,10,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step99332 : Forces 13 101 10 [2,5,0,0,0,1,0,4,0,8,6,3] [] Required := by
  refine splitGap ?_ step165386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165387⟩, step165388⟩, step165389⟩, True.intro⟩, step165390⟩, True.intro⟩, step165391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48713 : Forces 13 101 9 [2,5,0,0,0,1,0,4,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step99332
  decide +kernel

theorem step21363 : Forces 13 101 8 [2,5,0,0,0,1,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step48707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48708⟩, step48709⟩, step48710⟩, True.intro⟩, step48711⟩, True.intro⟩, step48712⟩, step48713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9921 : Forces 13 101 7 [2,5,0,0,0,1,0,4,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step21363
  decide +kernel

theorem step3931 : Forces 13 101 6 [2,5,0,0,0,1,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step9914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9915⟩, step9916⟩, step9917⟩, True.intro⟩, step9918⟩, True.intro⟩, step9919⟩, step9920⟩, step9921⟩, True.intro⟩
  decide +kernel

theorem step3932 : Forces 13 101 6 [2,0,5,0,0,1,0,4,0,0,0,3] [] Required := by
  refine priced 10001 [(278,p 0x1965931282649cc44d18831a3082),(555,p 0x1965931282649cc44d1883162082),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step3933 : Forces 13 101 6 [2,0,0,5,0,1,0,4,0,0,0,3] [] Required := by
  refine priced 10004 [(97,p 0x1965931282e51cc44829069a3082),(388,p 0x1965931282e51cc44829069a2882),(98,p 0x1965931282a49cc44829069a2882),(145,p 0x196592d282649cc3462904922082),(437,p 0x1965525282241cc3462904922082),(291,p 0x19294a0a1082),(583,p 0xb5ac1084)] ?_
  decide +kernel

theorem step3934 : Forces 13 101 6 [2,0,0,0,5,1,0,4,0,0,0,3] [] Required := by
  refine priced 10003 [(170,p 0x1965931283251cc28e52279a3082),(512,p 0x1965931282a51cc24e52269a3082),(57,p 0x1965931282649cc20e51a58e1882),(56,p 0x195494a438a1082),(1307,p 0x64a52838a1082),(114,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step3935 : Forces 13 101 6 [2,0,0,0,0,1,5,4,0,0,0,3] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3936 : Forces 13 101 6 [2,0,0,0,0,1,0,4,5,0,0,3] [] Required := by
  refine priced 9998 [(194,p 0x1964c524629054939899e69a3082),(48,p 0x1964c524629054939899e6962882),(193,p 0x1964c524629054939899a6962882),(130,p 0x1964c524629054939899a5922082),(161,p 0x1964c52462904c939899a5922082),(322,p 0x1964c52462904c939889a5922082),(81,p 0x62d61ce71238e1882),(645,p 0x316b1238a1082),(81,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step3937 : Forces 13 101 6 [2,0,0,0,0,1,0,4,0,5,0,3] [] Required := by
  refine priced 4 [(1,p 0x19316a2a525044839869a48e1882)] ?_
  decide +kernel

theorem step9922 : Forces 13 101 7 [2,0,0,0,0,1,0,4,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step9923 : Forces 13 101 7 [2,6,0,0,0,1,0,4,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9924 : Forces 13 101 7 [2,0,6,0,0,1,0,4,0,0,5,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9925 : Forces 13 101 7 [2,0,0,6,0,1,0,4,0,0,5,3] [] Required := by
  refine priced 9999 [(85,p 0x65931283261cc4c829079a3082),(86,p 0x65931282a51cc44829069a3082),(598,p 0x65931282649cc4472906922082),(513,p 0x65525282241cc3462904922082),(342,p 0x294a0a1082)] ?_
  decide +kernel

theorem step9926 : Forces 13 101 7 [2,0,0,0,6,1,0,4,0,0,5,3] [] Required := by
  refine priced 10004 [(620,p 0x65931282a51cc24e52269a3082),(10,p 0x65931282649cc20e51a48e1882),(64,p 0x6592d282241cc20e51a48e1882),(193,p 0x65525282241cc20e51a48e1882),(64,p 0x65525282241cc1ce51a48e1882),(620,p 0x5c94a438e1082),(309,p 0x294a0a1082)] ?_
  decide +kernel

theorem step9927 : Forces 13 101 7 [2,0,0,0,0,1,6,4,0,0,5,3] [] Required := by
  refine priced 10004 [(281,p 0x659312818938c498aa69a24082),(94,p 0x659312818938c4988a26922082),(257,p 0x194c94a069648e1882),(516,p 0x194c94a069638e1882),(257,p 0x65325281238e1082),(820,p 0x1525291238a1082)] ?_
  decide +kernel

theorem step9928 : Forces 13 101 7 [2,0,0,0,0,1,0,4,6,0,5,3] [] Required := by
  refine priced 9999 [(115,p 0x64c524629064c3989a269a3082),(690,p 0x64c52462904c939889e5962882),(229,p 0x64c52462904c939889a4922082),(977,p 0x38a1082)] ?_
  decide +kernel

theorem step21364 : Forces 13 101 8 [2,0,0,0,0,1,0,4,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step165392 : Forces 13 101 11 [2,7,0,0,0,1,0,4,0,6,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165393 : Forces 13 101 11 [2,7,10,0,0,1,0,4,0,6,5,3] [] Required := by
  refine priced 10000 [(714,p 0xc98941120e62268c41842082102),(357,p 0x5494a0890730d34420c2104),(1072,p 0x2a4a504483986922106),(357,p 0x1a2108)] ?_
  decide +kernel

theorem step348715 : Forces 13 101 13 [2,7,0,10,0,1,0,4,0,6,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step348716 : Forces 13 101 13 [2,7,12,10,0,1,0,4,0,6,5,3] [] Required := by
  refine priced 10001 [(769,p 0xc96941120e61e3148),(1539,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step348717 : Forces 13 101 13 [2,7,0,10,12,1,0,4,0,6,5,3] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0992730839439c834418820c2),(769,p 0x1525282241cc24318818c2),(770,p 0x18c6)] ?_
  decide +kernel

theorem step348718 : Forces 13 101 13 [2,7,0,10,0,1,12,4,0,6,5,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a04a4e252622314824418820c2),(2857,p 0x4a5218a50e18c4)] ?_
  decide +kernel

theorem step348719 : Forces 13 101 13 [2,7,0,10,0,1,0,4,12,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252672 : Forces 13 101 12 [2,7,0,10,0,1,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step348715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348716⟩, True.intro⟩, step348717⟩, True.intro⟩, step348718⟩, True.intro⟩, step348719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165394 : Forces 13 101 11 [2,7,0,10,0,1,0,4,0,6,5,3] [] Required := by
  refine advance 9 11 ?_ step252672
  decide +kernel

theorem step165395 : Forces 13 101 11 [2,7,0,0,10,1,0,4,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step165396 : Forces 13 101 11 [2,7,0,0,0,1,10,4,0,6,5,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step165397 : Forces 13 101 11 [2,7,0,0,0,1,0,4,10,6,5,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step99333 : Forces 13 101 10 [2,7,0,0,0,1,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step165392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165393⟩, step165394⟩, step165395⟩, True.intro⟩, step165396⟩, True.intro⟩, step165397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48714 : Forces 13 101 9 [2,7,0,0,0,1,0,4,0,6,5,3] [] Required := by
  refine advance 0 2 ?_ step99333
  decide +kernel

theorem step21365 : Forces 13 101 8 [2,7,0,0,0,1,0,4,0,6,5,3] [] Required := by
  refine advance 10 12 ?_ step48714
  decide +kernel

theorem step21366 : Forces 13 101 8 [2,0,7,0,0,1,0,4,0,6,5,3] [] Required := by
  refine priced 10000 [(682,p 0x1931282649cc44d1883122082),(454,p 0x192d282241cc44d1883122082),(455,p 0x2241cc34910830e1882),(1364,p 0x1084)] ?_
  decide +kernel

theorem step21367 : Forces 13 101 8 [2,0,0,7,0,1,0,4,0,6,5,3] [] Required := by
  refine priced 9998 [(769,p 0x1931282649cc4472906922082),(769,p 0x1525282241cc3462904921882),(1539,p 0x1084)] ?_
  decide +kernel

theorem step21368 : Forces 13 101 8 [2,0,0,0,7,1,0,4,0,6,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step21369 : Forces 13 101 8 [2,0,0,0,0,1,7,4,0,6,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step21370 : Forces 13 101 8 [2,0,0,0,0,1,0,4,7,6,5,3] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step9929 : Forces 13 101 7 [2,0,0,0,0,1,0,4,0,6,5,3] [] Required := by
  refine splitGap ?_ step21364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21365⟩, step21366⟩, step21367⟩, step21368⟩, True.intro⟩, step21369⟩, True.intro⟩, step21370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3938 : Forces 13 101 6 [2,0,0,0,0,1,0,4,0,0,5,3] [] Required := by
  refine splitGap ?_ step9922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9923⟩, step9924⟩, step9925⟩, step9926⟩, True.intro⟩, step9927⟩, True.intro⟩, step9928⟩, step9929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1348 : Forces 13 101 5 [2,0,0,0,0,1,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step3930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3931⟩, step3932⟩, step3933⟩, step3934⟩, True.intro⟩, step3935⟩, True.intro⟩, step3936⟩, step3937⟩, step3938⟩, True.intro⟩
  decide +kernel

theorem step3939 : Forces 13 101 6 [2,0,0,0,0,1,0,0,4,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939889e5962882),(1,p 0x32c98a4934c839879a4922082),(1,p 0xc98a51344739869638e1882)] ?_
  decide +kernel

theorem step9930 : Forces 13 101 7 [2,5,0,0,0,1,0,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9931 : Forces 13 101 7 [2,5,6,0,0,1,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(328,p 0xcb2629265528e62678c41862083102),(164,p 0xcb2629265324e61e68c41842082102),(656,p 0xcb262924d320e61e68841842082102),(491,p 0xcaa52924cf1ce61a2108),(1148,p 0x5ad6)] ?_
  decide +kernel

theorem step9932 : Forces 13 101 7 [2,5,0,6,0,1,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(103,p 0xcb2629265528e62649483c618830c2),(344,p 0xcb2629265528e622394834618830c2),(137,p 0xcb2629265324e61e314824418820c2),(619,p 0xcb262924d320e61e314824418820c2),(1615,p 0x5ad6)] ?_
  decide +kernel

theorem step9933 : Forces 13 101 7 [2,5,0,0,6,1,0,0,4,0,0,3] [] Required := by
  refine collision 0 2 4 6 7 ?_
  decide +kernel

theorem step9934 : Forces 13 101 7 [2,5,0,0,0,1,6,0,4,0,0,3] [] Required := by
  refine collision 0 2 5 7 7 ?_
  decide +kernel

theorem step9935 : Forces 13 101 7 [2,5,0,0,0,1,0,6,4,0,0,3] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4cf34618830c2),(571,p 0xcb2629231482649cc44d34418820c2),(286,p 0xcb25a9229482649cc3cd24418820c2),(286,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step9936 : Forces 13 101 7 [2,5,0,0,0,1,0,0,4,6,0,3] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step48715 : Forces 13 101 9 [2,5,0,0,0,1,0,0,4,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48716 : Forces 13 101 9 [2,5,8,0,0,1,0,0,4,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32629255324e61e68c41842082102),(1,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step48717 : Forces 13 101 9 [2,5,0,8,0,1,0,0,4,0,6,3] [] Required := by
  refine priced 42 [(2,p 0x32629265528e622394834618830c2),(1,p 0x32629255324e61e394824418820c2),(1,p 0x32629255324e61e314824418820c2),(1,p 0x3262924d120e61e314824418820c2)] ?_
  decide +kernel

theorem step48718 : Forces 13 101 9 [2,5,0,0,8,1,0,0,4,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step48719 : Forces 13 101 9 [2,5,0,0,0,1,8,0,4,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step48720 : Forces 13 101 9 [2,5,0,0,0,1,0,8,4,0,6,3] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48721 : Forces 13 101 9 [2,5,0,0,0,1,0,0,4,8,6,3] [] Required := by
  refine priced 40 [(3,p 0xca649cc3cd24418820c2),(1,p 0x9a641cc3cd24418820c2),(4,p 0x99e39cc3cd24318818c2)] ?_
  decide +kernel

theorem step21371 : Forces 13 101 8 [2,5,0,0,0,1,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step48715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48716⟩, step48717⟩, step48718⟩, True.intro⟩, step48719⟩, step48720⟩, True.intro⟩, step48721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9937 : Forces 13 101 7 [2,5,0,0,0,1,0,0,4,0,6,3] [] Required := by
  refine advance 0 2 ?_ step21371
  decide +kernel

theorem step3940 : Forces 13 101 6 [2,5,0,0,0,1,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step9930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9931⟩, step9932⟩, step9933⟩, True.intro⟩, step9934⟩, step9935⟩, True.intro⟩, step9936⟩, step9937⟩, True.intro⟩
  decide +kernel

theorem step3941 : Forces 13 101 6 [2,0,5,0,0,1,0,0,4,0,0,3] [] Required := by
  refine priced 16 [(2,p 0x1964c524aa649cc3cd1883122082),(1,p 0x1954a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step3942 : Forces 13 101 6 [2,0,0,5,0,1,0,0,4,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3943 : Forces 13 101 6 [2,0,0,0,5,1,0,0,4,0,0,3] [] Required := by
  refine priced 4999 [(360,p 0x1964c524caa51cc24e51e69a3082),(106,p 0x1964c52499e39cc1ce51a38e1882),(32,p 0x65931492678e730739438e1882),(21,p 0x65931492678e730739438e1082),(32,p 0x64a52878e730739438e1082),(53,p 0x3252943c739838e1082)] ?_
  decide +kernel

theorem step3944 : Forces 13 101 6 [2,0,0,0,0,1,5,0,4,0,0,3] [] Required := by
  refine priced 9998 [(156,p 0x1964c524c98838c418aa279e3882),(313,p 0x1964c524a92838941879e5922082),(156,p 0x1964c524a92838941879e4922082),(625,p 0x1964c524992838941879a4922082),(469,p 0xc94a50529438a1082),(312,p 0x18b58529438a1082)] ?_
  decide +kernel

theorem step3945 : Forces 13 101 6 [2,0,0,0,0,1,0,5,4,0,0,3] [] Required := by
  refine priced 9998 [(194,p 0x1964c524629054939899e69a3082),(48,p 0x1964c524629054939899e6962882),(193,p 0x1964c524629054939899a6962882),(130,p 0x1964c524629054939899a5922082),(161,p 0x1964c52462904c939899a5922082),(322,p 0x1964c52462904c939889a5922082),(81,p 0x62d61ce71238e1882),(645,p 0x316b1238a1082),(81,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step3946 : Forces 13 101 6 [2,0,0,0,0,1,0,0,4,5,0,3] [] Required := by
  refine priced 10001 [(263,p 0x19316a18b49954a39899e69a3082),(461,p 0x19316a18b49554939879a4922082),(460,p 0x19316a18b49544739879a4922082),(132,p 0x19316a18b49544739879a48e1882),(131,p 0x19316a18b4933c739879a38e1882),(132,p 0x19316a18b4933c739879238e1882)] ?_
  decide +kernel

theorem step9938 : Forces 13 101 7 [2,0,0,0,0,1,0,0,4,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step9939 : Forces 13 101 7 [2,6,0,0,0,1,0,0,4,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9940 : Forces 13 101 7 [2,0,6,0,0,1,0,0,4,0,5,3] [] Required := by
  refine priced 10000 [(238,p 0x64c524ca649cc44d1883122082),(952,p 0x64c524aa649cc3cd1883122082),(239,p 0x5ca52499e39cc34910830e1882),(476,p 0xa52889e39cc18a50e1882)] ?_
  decide +kernel

theorem step9941 : Forces 13 101 7 [2,0,0,6,0,1,0,0,4,0,5,3] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step9942 : Forces 13 101 7 [2,0,0,0,6,1,0,0,4,0,5,3] [] Required := by
  refine priced 10002 [(301,p 0x64c524caa51cc24e51e79a3082),(362,p 0x64c524ca649cc20e51e5962882),(60,p 0x64c524ca649cc1ce51a48e1882),(482,p 0x64c5249a241cc1ce51a48e1882),(662,p 0x38a1082)] ?_
  decide +kernel

theorem step9943 : Forces 13 101 7 [2,0,0,0,0,1,6,0,4,0,5,3] [] Required := by
  refine priced 25 [(1,p 0x64c524a92838941899e6922082),(1,p 0x64c524992838941879a4922082),(1,p 0x64c524992838841879a4922082),(1,p 0x64c524992838841879a48e1882)] ?_
  decide +kernel

theorem step9944 : Forces 13 101 7 [2,0,0,0,0,1,0,6,4,0,5,3] [] Required := by
  refine priced 9999 [(115,p 0x64c524629064c3989a269a3082),(690,p 0x64c52462904c939889e5962882),(229,p 0x64c52462904c939889a4922082),(977,p 0x38a1082)] ?_
  decide +kernel

theorem step9945 : Forces 13 101 7 [2,0,0,0,0,1,0,0,4,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step3947 : Forces 13 101 6 [2,0,0,0,0,1,0,0,4,0,5,3] [] Required := by
  refine splitGap ?_ step9938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9939⟩, step9940⟩, step9941⟩, step9942⟩, True.intro⟩, step9943⟩, step9944⟩, True.intro⟩, step9945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1349 : Forces 13 101 5 [2,0,0,0,0,1,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step3939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3940⟩, step3941⟩, step3942⟩, step3943⟩, True.intro⟩, step3944⟩, step3945⟩, True.intro⟩, step3946⟩, step3947⟩, True.intro⟩
  decide +kernel

theorem step1350 : Forces 13 101 5 [2,0,0,0,0,1,0,0,0,4,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d45d544839879a4922082),(1,p 0x3262d45d544839879a48e1882)] ?_
  decide +kernel

theorem step3948 : Forces 13 101 6 [2,0,0,0,0,1,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step3949 : Forces 13 101 6 [2,5,0,0,0,1,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
