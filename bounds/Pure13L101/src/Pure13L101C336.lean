import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5298 : Forces 13 101 7 [1,0,5,0,0,2,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step26711 : Forces 13 101 9 [1,6,5,0,0,2,0,4,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step26712 : Forces 13 101 9 [1,6,5,8,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26713 : Forces 13 101 9 [1,6,5,0,8,2,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(704,p 0x65964c4a0a94730939488c41862083102),(141,p 0x32ca64a504483982108),(282,p 0x6554c94a039ce),(1549,p 0x325294)] ?_
  decide +kernel

theorem step26714 : Forces 13 101 9 [1,6,5,0,0,2,8,4,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step26715 : Forces 13 101 9 [1,6,5,0,0,2,0,4,8,0,0,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step26716 : Forces 13 101 9 [1,6,5,0,0,2,0,4,0,8,0,3] [] Required := by
  refine priced 9997 [(130,p 0x64c5a8c98941524e62278c41862083102),(389,p 0x64c5a8c98941524e62268c41862083102),(130,p 0x64c5a8c96941324e62268c41862083102),(1039,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step26717 : Forces 13 101 9 [1,6,5,0,0,2,0,4,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12146 : Forces 13 101 8 [1,6,5,0,0,2,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step26711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26712⟩, step26713⟩, True.intro⟩, step26714⟩, True.intro⟩, step26715⟩, step26716⟩, step26717⟩, True.intro⟩
  decide +kernel

theorem step5299 : Forces 13 101 7 [1,6,5,0,0,2,0,4,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step12146
  decide +kernel

theorem step5300 : Forces 13 101 7 [1,0,5,6,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(70,p 0xcb2c98941930e622414820a31a3082),(423,p 0xcb2c98941524e61e314818a3122082),(422,p 0xcb2a92941324e61a314818a3122082),(282,p 0xcb2a92941120e61a314818a3122082),(423,p 0x6595494a0890730d18a4122082),(211,p 0x2e5294)] ?_
  decide +kernel

theorem step5301 : Forces 13 101 7 [1,0,5,0,6,2,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(182,p 0xcb2c98941528e612729120831a3082),(454,p 0xcb2c98941524e612728d18831a3082),(546,p 0xcb2a94941120e60e728b10830e1882),(727,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step5302 : Forces 13 101 7 [1,0,5,0,0,2,6,4,0,0,0,3] [] Required := by
  refine priced 9998 [(333,p 0xcb2c98940c49c624c5512083224082),(1334,p 0x32baa4a5034910830e1882)] ?_
  decide +kernel

theorem step5303 : Forces 13 101 7 [1,0,5,0,0,2,0,4,6,0,0,3] [] Required := by
  refine priced 10003 [(308,p 0xcb2629231482a49cc4cd18831a3082),(69,p 0xcb2629231482a49cc4cd1883122082),(308,p 0xcb2629231482a49cc44d1883122082),(377,p 0xcb262922d482649cc3cd1883122082),(137,p 0x19294a2649cc34910830e1882),(924,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5304 : Forces 13 101 7 [1,0,5,0,0,2,0,4,0,6,0,3] [] Required := by
  refine priced 10001 [(227,p 0xc98b51931282649cc44d18831a3082),(228,p 0xc98b51931282649cc44d1883122082),(454,p 0xc98b51929282241cc44d1883122082),(909,p 0xc98b51525282241cc34910830e1882)] ?_
  decide +kernel

theorem step12147 : Forces 13 101 8 [1,0,5,0,0,2,0,4,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step110491 : Forces 13 101 11 [1,7,5,0,0,2,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110492 : Forces 13 101 11 [1,7,5,10,0,2,0,4,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110493 : Forces 13 101 11 [1,7,5,0,10,2,0,4,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step110494 : Forces 13 101 11 [1,7,5,0,0,2,10,4,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step110495 : Forces 13 101 11 [1,7,5,0,0,2,0,4,10,0,6,3] [] Required := by
  refine priced 40 [(1,p 0x19314918a41324e62268c41862083102),(3,p 0x19314918a41324e62268c41842082102),(2,p 0x5a944483986922106)] ?_
  decide +kernel

theorem step110496 : Forces 13 101 11 [1,7,5,0,0,2,0,4,0,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x264a503c73986922106)] ?_
  decide +kernel

theorem step58207 : Forces 13 101 10 [1,7,5,0,0,2,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step110491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110492⟩, step110493⟩, True.intro⟩, step110494⟩, True.intro⟩, step110495⟩, step110496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26718 : Forces 13 101 9 [1,7,5,0,0,2,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58207
  decide +kernel

theorem step12148 : Forces 13 101 8 [1,7,5,0,0,2,0,4,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26718
  decide +kernel

theorem step12149 : Forces 13 101 8 [1,0,5,7,0,2,0,4,0,0,6,3] [] Required := by
  refine priced 10002 [(122,p 0x32c98941930e626414820a31a3082),(488,p 0x32c98941324e61e314818a3122082),(122,p 0x32b94941324e61e314818a3122082),(488,p 0x32a92941120e61a314818a3122082),(365,p 0x65325282241cc18a5122082)] ?_
  decide +kernel

theorem step12150 : Forces 13 101 8 [1,0,5,0,7,2,0,4,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12151 : Forces 13 101 8 [1,0,5,0,0,2,7,4,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12152 : Forces 13 101 8 [1,0,5,0,0,2,0,4,7,0,6,3] [] Required := by
  refine priced 16 [(2,p 0x3262922d482649cc44d1883122082),(1,p 0xe1882)] ?_
  decide +kernel

theorem step12153 : Forces 13 101 8 [1,0,5,0,0,2,0,4,0,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x192d282241cc44d1883122082),(1,p 0x1525282241cc34910830e1882)] ?_
  decide +kernel

theorem step5305 : Forces 13 101 7 [1,0,5,0,0,2,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step12147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12148⟩, True.intro⟩, step12149⟩, step12150⟩, True.intro⟩, step12151⟩, True.intro⟩, step12152⟩, step12153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1981 : Forces 13 101 6 [1,0,5,0,0,2,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step5298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5299⟩, True.intro⟩, step5300⟩, step5301⟩, True.intro⟩, step5302⟩, True.intro⟩, step5303⟩, step5304⟩, step5305⟩, True.intro⟩
  decide +kernel

theorem step5306 : Forces 13 101 7 [1,0,0,5,0,2,0,4,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step5307 : Forces 13 101 7 [1,6,0,5,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb2c98941528e622414834518828c2),(1,p 0xcb2a94941120e61a314824418820c2),(4,p 0x5ad6)] ?_
  decide +kernel

theorem step5308 : Forces 13 101 7 [1,0,6,5,0,2,0,4,0,0,0,3] [] Required := by
  refine priced 10000 [(70,p 0xcb2c98941930e622414820a31a3082),(423,p 0xcb2c98941524e61e314818a3122082),(422,p 0xcb2a92941324e61a314818a3122082),(282,p 0xcb2a92941120e61a314818a3122082),(423,p 0x6595494a0890730d18a4122082),(211,p 0x2e5294)] ?_
  decide +kernel

theorem step5309 : Forces 13 101 7 [1,0,0,5,6,2,0,4,0,0,0,3] [] Required := by
  refine priced 10002 [(161,p 0xcb2c98941930e618728b3908a24082),(592,p 0xcb2c98941320e610728839069a3082),(725,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5310 : Forces 13 101 7 [1,0,0,5,0,2,6,4,0,0,0,3] [] Required := by
  refine priced 10002 [(358,p 0xcb2c98940c49c624c54929089e3882),(144,p 0xcb2c98940c49c5a4c4482906922082),(520,p 0xcb299294062944922082),(349,p 0x192d4a0a1082)] ?_
  decide +kernel

theorem step5311 : Forces 13 101 7 [1,0,0,5,0,2,0,4,6,0,0,3] [] Required := by
  refine priced 10003 [(769,p 0xcb2629231482a49cc4472906962882),(193,p 0xcb2629231482649cc3462904922082),(192,p 0x65729492649cc3462904922082),(769,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5312 : Forces 13 101 7 [1,0,0,5,0,2,0,4,0,6,0,3] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a51cc4482906962882),(1,p 0xc98b51529282241cc3462904922082),(1,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step12154 : Forces 13 101 8 [1,0,0,5,0,2,0,4,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step110497 : Forces 13 101 11 [1,7,0,5,0,2,0,4,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110498 : Forces 13 101 11 [1,7,10,5,0,2,0,4,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110499 : Forces 13 101 11 [1,7,0,5,10,2,0,4,0,0,6,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177525 : Forces 13 101 12 [1,7,0,5,0,2,10,4,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step177526 : Forces 13 101 12 [1,7,11,5,0,2,10,4,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 16 ?_
  decide +kernel

theorem step177527 : Forces 13 101 12 [1,7,0,5,11,2,10,4,0,0,6,3] [] Required := by
  refine collision 3 5 5 8 16 ?_
  decide +kernel

theorem step177528 : Forces 13 101 12 [1,7,0,5,0,2,10,4,11,0,6,3] [] Required := by
  refine priced 10002 [(139,p 0xc98a48c520528e294626414834618830c2),(972,p 0x326292294822314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step355267 : Forces 13 101 14 [1,7,0,5,0,2,10,4,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step355268 : Forces 13 101 14 [1,7,13,5,0,2,10,4,0,11,6,3] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step355269 : Forces 13 101 14 [1,7,0,5,13,2,10,4,0,11,6,3] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step355270 : Forces 13 101 14 [1,7,0,5,0,2,10,4,13,11,6,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step265432 : Forces 13 101 13 [1,7,0,5,0,2,10,4,0,11,6,3] [] Required := by
  refine splitGap ?_ step355267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355268⟩, True.intro⟩, step355269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177529 : Forces 13 101 12 [1,7,0,5,0,2,10,4,0,11,6,3] [] Required := by
  refine advance 5 7 ?_ step265432
  decide +kernel

theorem step110500 : Forces 13 101 11 [1,7,0,5,0,2,10,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step177525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177526⟩, True.intro⟩, step177527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177528⟩, step177529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110501 : Forces 13 101 11 [1,7,0,5,0,2,0,4,10,0,6,3] [] Required := by
  refine priced 9999 [(222,p 0x19314918a41524e622414834618830c2),(445,p 0x19314918a41324e622394834418820c2),(222,p 0x19314916a41324e61e314834418820c2),(333,p 0x192d4914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step177530 : Forces 13 101 12 [1,7,0,5,0,2,0,4,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177531 : Forces 13 101 12 [1,7,11,5,0,2,0,4,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step177532 : Forces 13 101 12 [1,7,0,5,11,2,0,4,0,10,6,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step265433 : Forces 13 101 13 [1,7,0,5,0,2,11,4,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step265434 : Forces 13 101 13 [1,7,12,5,0,2,11,4,0,10,6,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step265435 : Forces 13 101 13 [1,7,0,5,12,2,11,4,0,10,6,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step265436 : Forces 13 101 13 [1,7,0,5,0,2,11,4,12,10,6,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step177533 : Forces 13 101 12 [1,7,0,5,0,2,11,4,0,10,6,3] [] Required := by
  refine splitGap ?_ step265433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265434⟩, True.intro⟩, step265435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177534 : Forces 13 101 12 [1,7,0,5,0,2,0,4,11,10,6,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110502 : Forces 13 101 11 [1,7,0,5,0,2,0,4,0,10,6,3] [] Required := by
  refine splitGap ?_ step177530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177531⟩, True.intro⟩, step177532⟩, True.intro⟩, step177533⟩, True.intro⟩, step177534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58208 : Forces 13 101 10 [1,7,0,5,0,2,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step110497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110498⟩, True.intro⟩, step110499⟩, True.intro⟩, step110500⟩, True.intro⟩, step110501⟩, step110502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26719 : Forces 13 101 9 [1,7,0,5,0,2,0,4,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58208
  decide +kernel

theorem step12155 : Forces 13 101 8 [1,7,0,5,0,2,0,4,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step26719
  decide +kernel

theorem step12156 : Forces 13 101 8 [1,0,7,5,0,2,0,4,0,0,6,3] [] Required := by
  refine priced 10002 [(122,p 0x32c98941930e626414820a31a3082),(488,p 0x32c98941324e61e314818a3122082),(122,p 0x32b94941324e61e314818a3122082),(488,p 0x32a92941120e61a314818a3122082),(365,p 0x65325282241cc18a5122082)] ?_
  decide +kernel

theorem step12157 : Forces 13 101 8 [1,0,0,5,7,2,0,4,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12158 : Forces 13 101 8 [1,0,0,5,0,2,7,4,0,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12159 : Forces 13 101 8 [1,0,0,5,0,2,0,4,7,0,6,3] [] Required := by
  refine priced 9999 [(370,p 0x32629231482a51cc4c829079a3082),(371,p 0x32629231482649cc3c62906922082),(370,p 0x32629229482649cc3462904922082),(926,p 0xa1082)] ?_
  decide +kernel

theorem step26720 : Forces 13 101 9 [1,0,0,5,0,2,0,4,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step26721 : Forces 13 101 9 [1,8,0,5,0,2,0,4,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step26722 : Forces 13 101 9 [1,0,8,5,0,2,0,4,0,7,6,3] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step26723 : Forces 13 101 9 [1,0,0,5,8,2,0,4,0,7,6,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step26724 : Forces 13 101 9 [1,0,0,5,0,2,8,4,0,7,6,3] [] Required := by
  refine priced 9998 [(769,p 0xc98940949c4a4c4472906922082),(769,p 0x2a4a5034629048e1882),(770,p 0x38a1082),(384,p 0xa1082)] ?_
  decide +kernel

theorem step26725 : Forces 13 101 9 [1,0,0,5,0,2,0,4,8,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step12160 : Forces 13 101 8 [1,0,0,5,0,2,0,4,0,7,6,3] [] Required := by
  refine splitGap ?_ step26720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26721⟩, step26722⟩, True.intro⟩, step26723⟩, True.intro⟩, step26724⟩, True.intro⟩, step26725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5313 : Forces 13 101 7 [1,0,0,5,0,2,0,4,0,0,6,3] [] Required := by
  refine splitGap ?_ step12154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12155⟩, step12156⟩, True.intro⟩, step12157⟩, True.intro⟩, step12158⟩, True.intro⟩, step12159⟩, step12160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1982 : Forces 13 101 6 [1,0,0,5,0,2,0,4,0,0,0,3] [] Required := by
  refine splitGap ?_ step5306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5307⟩, step5308⟩, True.intro⟩, step5309⟩, True.intro⟩, step5310⟩, True.intro⟩, step5311⟩, step5312⟩, step5313⟩, True.intro⟩
  decide +kernel

theorem step1983 : Forces 13 101 6 [1,0,0,0,5,2,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(588,p 0x1965931282a49cc24e51e69a3082),(294,p 0x1965729282241cc20e51a58e1882),(294,p 0x1965729282241cc20e51a38e1882),(589,p 0x64a52838a1082),(196,p 0x316b0a1082),(196,p 0xc5ac1084)] ?_
  decide +kernel

theorem step1984 : Forces 13 101 6 [1,0,0,0,0,2,5,4,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0x1965931281893894988a25962882),(1,p 0xcb2a92940949c7964922082),(1,p 0xcb2992940949c79648e1882),(1,p 0x64a52859238a1082)] ?_
  decide +kernel

theorem step1985 : Forces 13 101 6 [1,0,0,0,0,2,0,4,5,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

end Pure13L101
