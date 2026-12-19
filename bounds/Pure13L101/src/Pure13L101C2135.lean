import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3894 : Forces 13 101 6 [2,0,0,0,0,1,0,0,0,0,3,4] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step3895 : Forces 13 101 6 [2,5,0,0,0,1,0,0,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step9861 : Forces 13 101 7 [2,0,5,0,0,1,0,0,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step9862 : Forces 13 101 7 [2,6,5,0,0,1,0,0,0,0,3,4] [] Required := by
  refine priced 10000 [(1111,p 0x6574d120e61e68841842082102),(1111,p 0x194d33c73986922106),(1111,p 0x55344f1ce61a2108),(2223,p 0x264210)] ?_
  decide +kernel

theorem step9863 : Forces 13 101 7 [2,0,5,6,0,1,0,0,0,0,3,4] [] Required := by
  refine priced 10002 [(10,p 0x65965528e62639481ca31a3082),(147,p 0x6595d324e62639481ca31a3082),(10,p 0x6595d324e622314818a31a3082),(629,p 0x6595d324e622314818a3122082),(216,p 0x32caa990730f18a4122082),(216,p 0xcaa9a241cc18a5122082),(245,p 0xca689e39cc18a50e1882),(246,p 0xba689e39cc18a50e1882)] ?_
  decide +kernel

theorem step9864 : Forces 13 101 7 [2,0,5,0,6,1,0,0,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9865 : Forces 13 101 7 [2,0,5,0,0,1,6,0,0,0,3,4] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9866 : Forces 13 101 7 [2,0,5,0,0,1,0,6,0,0,3,4] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9867 : Forces 13 101 7 [2,0,5,0,0,1,0,0,6,0,3,4] [] Required := by
  refine priced 10000 [(78,p 0x64c524ca649cc44d1883162882),(1094,p 0x64c524aa649cc3cd1883122082),(156,p 0x64c5249a239cc3c910830e1882),(78,p 0x5ca52499e39cc34910830e1882),(469,p 0xa52899e39cc18a50e1882)] ?_
  decide +kernel

theorem step9868 : Forces 13 101 7 [2,0,5,0,0,1,0,0,0,6,3,4] [] Required := by
  refine priced 10000 [(109,p 0x32ca649cc44d1883122082),(157,p 0x32ca641cc3cd1883122082),(421,p 0x32ca241cc3cd1883122082),(157,p 0x329a241cc3cd1083122082),(125,p 0x329a241cc3cd10830e1882),(484,p 0x2a9a241cc3cd10830e1882),(16,p 0x2a9a241cc34910830e1882),(484,p 0x2a8a241cc34910830e1882),(125,p 0xaa278e730d10840e1882)] ?_
  decide +kernel

theorem step3896 : Forces 13 101 6 [2,0,5,0,0,1,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step9861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9862⟩, True.intro⟩, step9863⟩, step9864⟩, True.intro⟩, step9865⟩, step9866⟩, step9867⟩, step9868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3897 : Forces 13 101 6 [2,0,0,5,0,1,0,0,0,0,3,4] [] Required := by
  refine priced 10002 [(714,p 0xcb2ca649cc4472906922082),(715,p 0xcae9a241cc3c62904922082)] ?_
  decide +kernel

theorem step3898 : Forces 13 101 6 [2,0,0,0,5,1,0,0,0,0,3,4] [] Required := by
  refine priced 10000 [(612,p 0xcb2caa49cc24e51e69a3082),(408,p 0xcae9a239cc1ce51a38e1882),(409,p 0xca69a239cc1ce51638e1882),(204,p 0x194c842038a1082),(102,p 0xa1082)] ?_
  decide +kernel

theorem step3899 : Forces 13 101 6 [2,0,0,0,0,1,5,0,0,0,3,4] [] Required := by
  refine priced 10003 [(278,p 0xcb2c98838c4189a279e3882),(833,p 0xcb2992838841879a4922082),(278,p 0xca6890838841879238e1882)] ?_
  decide +kernel

theorem step9869 : Forces 13 101 7 [2,0,0,0,0,1,0,5,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step99240 : Forces 13 101 10 [2,6,0,0,0,1,0,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165262 : Forces 13 101 11 [2,6,9,0,0,1,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step165263 : Forces 13 101 11 [2,6,9,10,0,1,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165264 : Forces 13 101 11 [2,6,9,0,10,1,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(500,p 0x1964c4a0992730839478c41862083102),(333,p 0x1964c4a0992730839468c41842082102),(584,p 0xca64a504483982108),(250,p 0xca64a503c73982108)] ?_
  decide +kernel

theorem step165265 : Forces 13 101 11 [2,6,9,0,0,1,10,5,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step165266 : Forces 13 101 11 [2,6,9,0,0,1,0,5,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step165267 : Forces 13 101 11 [2,6,9,0,0,1,0,5,0,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step99241 : Forces 13 101 10 [2,6,9,0,0,1,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step165262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165263⟩, step165264⟩, True.intro⟩, step165265⟩, True.intro⟩, step165266⟩, step165267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165268 : Forces 13 101 11 [2,6,0,9,0,1,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165269 : Forces 13 101 11 [2,6,10,9,0,1,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step165270 : Forces 13 101 11 [2,6,0,9,10,1,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step165271 : Forces 13 101 11 [2,6,0,9,0,1,10,5,0,0,3,4] [] Required := by
  refine priced 9999 [(119,p 0x1964c4a0624e312626414844718830c2),(357,p 0x1964c4a0624e31262641483c618830c2),(238,p 0x65325281a294824318818c2),(476,p 0x194c94a0314a24318818c2),(239,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step165272 : Forces 13 101 11 [2,6,0,9,0,1,0,5,10,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622394834618820c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step252500 : Forces 13 101 12 [2,6,0,9,0,1,0,5,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252501 : Forces 13 101 12 [2,6,11,9,0,1,0,5,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step252502 : Forces 13 101 12 [2,6,0,9,11,1,0,5,0,10,3,4] [] Required := by
  refine priced 50 [(3,p 0x64c4a0992730839441c834618830c2),(2,p 0x64c4a0992730839441c82c418820c2)] ?_
  decide +kernel

theorem step252503 : Forces 13 101 12 [2,6,0,9,0,1,11,5,0,10,3,4] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step252504 : Forces 13 101 12 [2,6,0,9,0,1,0,5,11,10,3,4] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step165273 : Forces 13 101 11 [2,6,0,9,0,1,0,5,0,10,3,4] [] Required := by
  refine splitGap ?_ step252500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252501⟩, True.intro⟩, step252502⟩, True.intro⟩, step252503⟩, True.intro⟩, step252504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99242 : Forces 13 101 10 [2,6,0,9,0,1,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step165268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165269⟩, True.intro⟩, step165270⟩, True.intro⟩, step165271⟩, True.intro⟩, step165272⟩, step165273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252505 : Forces 13 101 12 [2,6,0,0,9,1,0,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348556 : Forces 13 101 13 [2,6,11,0,9,1,0,5,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348557 : Forces 13 101 13 [2,6,11,12,9,1,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348558 : Forces 13 101 13 [2,6,11,0,9,1,12,5,0,0,3,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step348559 : Forces 13 101 13 [2,6,11,0,9,1,0,5,12,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step348560 : Forces 13 101 13 [2,6,11,0,9,1,0,5,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step252506 : Forces 13 101 12 [2,6,11,0,9,1,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step348556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348557⟩, True.intro⟩, True.intro⟩, step348558⟩, True.intro⟩, step348559⟩, step348560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252507 : Forces 13 101 12 [2,6,0,11,9,1,0,5,0,0,3,4] [] Required := by
  refine priced 10002 [(667,p 0x1964c4a0992730839441c834618830c2),(666,p 0xcae4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step252508 : Forces 13 101 12 [2,6,0,0,9,1,11,5,0,0,3,4] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0624e292612929134618828c2),(454,p 0x653252812938b24418818c2),(909,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252509 : Forces 13 101 12 [2,6,0,0,9,1,0,5,11,0,3,4] [] Required := by
  refine priced 9998 [(301,p 0x19314918a4172ce612729134618830c2),(75,p 0x19314918a41324e610728f34618830c2),(601,p 0x19314918a41324e610728d34418820c2)] ?_
  decide +kernel

theorem step348561 : Forces 13 101 13 [2,6,0,0,9,1,0,5,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348562 : Forces 13 101 13 [2,6,12,0,9,1,0,5,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step348563 : Forces 13 101 13 [2,6,0,12,9,1,0,5,0,11,3,4] [] Required := by
  refine priced 10002 [(222,p 0x64c4a0a92730939441c834618830c2),(445,p 0x64c4a0a92730939441c834618828c2),(222,p 0x64c4a0990730839441c834618828c2)] ?_
  decide +kernel

theorem step348564 : Forces 13 101 13 [2,6,0,0,9,1,12,5,0,11,3,4] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step348565 : Forces 13 101 13 [2,6,0,0,9,1,0,5,12,11,3,4] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d34418820c2)] ?_
  decide +kernel

theorem step252510 : Forces 13 101 12 [2,6,0,0,9,1,0,5,0,11,3,4] [] Required := by
  refine splitGap ?_ step348561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348562⟩, step348563⟩, True.intro⟩, True.intro⟩, step348564⟩, True.intro⟩, step348565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165274 : Forces 13 101 11 [2,6,0,0,9,1,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step252505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252506⟩, step252507⟩, True.intro⟩, True.intro⟩, step252508⟩, True.intro⟩, step252509⟩, step252510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99243 : Forces 13 101 10 [2,6,0,0,9,1,0,5,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step165274
  decide +kernel

theorem step99244 : Forces 13 101 10 [2,6,0,0,0,1,9,5,0,0,3,4] [] Required := by
  refine priced 10000 [(323,p 0x32c92940949c4a4c44d24418820c2),(645,p 0x32b92940949c4a4c44d24418820c2),(322,p 0x195c94a04a4e3cd24418820c2),(323,p 0xcaa4a5034b1c318818c2),(322,p 0xca64a5034b1c318818c2),(323,p 0x194c94a069218c6)] ?_
  decide +kernel

theorem step99245 : Forces 13 101 10 [2,6,0,0,0,1,0,5,9,0,3,4] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc44f34618830c2),(2,p 0x3262922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step165275 : Forces 13 101 11 [2,6,0,0,0,1,0,5,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165276 : Forces 13 101 11 [2,6,10,0,0,1,0,5,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step252511 : Forces 13 101 12 [2,6,0,10,0,1,0,5,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252512 : Forces 13 101 12 [2,6,11,10,0,1,0,5,0,9,3,4] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step252513 : Forces 13 101 12 [2,6,0,10,11,1,0,5,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step252514 : Forces 13 101 12 [2,6,0,10,0,1,11,5,0,9,3,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step252515 : Forces 13 101 12 [2,6,0,10,0,1,0,5,11,9,3,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step165277 : Forces 13 101 11 [2,6,0,10,0,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step252511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252512⟩, True.intro⟩, step252513⟩, True.intro⟩, step252514⟩, True.intro⟩, step252515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403592 : Forces 13 101 14 [2,6,0,0,10,1,0,5,0,9,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step431925 : Forces 13 101 15 [2,6,13,0,10,1,0,5,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step444453 : Forces 13 101 16 [2,6,13,14,10,1,0,5,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step444454 : Forces 13 101 16 [2,6,13,14,10,1,15,5,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step444455 : Forces 13 101 16 [2,6,13,14,10,1,0,5,15,9,3,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step431926 : Forces 13 101 15 [2,6,13,14,10,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step444453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444454⟩, True.intro⟩, step444455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431927 : Forces 13 101 15 [2,6,13,0,10,1,14,5,0,9,3,4] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step431928 : Forces 13 101 15 [2,6,13,0,10,1,0,5,14,9,3,4] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step403593 : Forces 13 101 14 [2,6,13,0,10,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step431925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431926⟩, True.intro⟩, True.intro⟩, step431927⟩, True.intro⟩, step431928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431929 : Forces 13 101 15 [2,6,0,13,10,1,0,5,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step444456 : Forces 13 101 16 [2,6,14,13,10,1,0,5,0,9,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step444457 : Forces 13 101 16 [2,6,14,13,10,1,15,5,0,9,3,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step444458 : Forces 13 101 16 [2,6,14,13,10,1,0,5,15,9,3,4] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step431930 : Forces 13 101 15 [2,6,14,13,10,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step444456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444457⟩, True.intro⟩, step444458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431931 : Forces 13 101 15 [2,6,0,13,10,1,14,5,0,9,3,4] [] Required := by
  refine priced 3 [(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431932 : Forces 13 101 15 [2,6,0,13,10,1,0,5,14,9,3,4] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step403594 : Forces 13 101 14 [2,6,0,13,10,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step431929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431931⟩, True.intro⟩, step431932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403595 : Forces 13 101 14 [2,6,0,0,10,1,13,5,0,9,3,4] [] Required := by
  refine priced 4 [(1,p 0xa94940b1c318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step403596 : Forces 13 101 14 [2,6,0,0,10,1,0,5,13,9,3,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce61272913c618830c2),(128,p 0x172ce610729134618830c2),(45,p 0x1528e610728f34618830c2),(21,p 0x1120e610728f34418820c2),(12,p 0x1120e610728d24418820c2),(907,p 0x1120e60e728d24418820c2),(21,p 0x1120e60e728d24318818c2),(317,p 0x1120e60e728d1c318818c2),(66,p 0x89073091c318818c2),(140,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step348566 : Forces 13 101 13 [2,6,0,0,10,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step403592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403593⟩, step403594⟩, True.intro⟩, True.intro⟩, step403595⟩, True.intro⟩, step403596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252516 : Forces 13 101 12 [2,6,0,0,10,1,0,5,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step348566
  decide +kernel

theorem step165278 : Forces 13 101 11 [2,6,0,0,10,1,0,5,0,9,3,4] [] Required := by
  refine advance 4 6 ?_ step252516
  decide +kernel

theorem step165279 : Forces 13 101 11 [2,6,0,0,0,1,10,5,0,9,3,4] [] Required := by
  refine collision 5 8 9 12 16 ?_
  decide +kernel

theorem step165280 : Forces 13 101 11 [2,6,0,0,0,1,0,5,10,9,3,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99246 : Forces 13 101 10 [2,6,0,0,0,1,0,5,0,9,3,4] [] Required := by
  refine splitGap ?_ step165275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165276⟩, step165277⟩, step165278⟩, True.intro⟩, step165279⟩, True.intro⟩, step165280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48646 : Forces 13 101 9 [2,6,0,0,0,1,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step99240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99241⟩, step99242⟩, step99243⟩, True.intro⟩, step99244⟩, True.intro⟩, step99245⟩, step99246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21319 : Forces 13 101 8 [2,6,0,0,0,1,0,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step48646
  decide +kernel

theorem step9870 : Forces 13 101 7 [2,6,0,0,0,1,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step21319
  decide +kernel

theorem step9871 : Forces 13 101 7 [2,0,6,0,0,1,0,5,0,0,3,4] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9872 : Forces 13 101 7 [2,0,0,6,0,1,0,5,0,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x65931282a49cc4482906962082),(666,p 0x65725282241cc3462904922082),(1334,p 0x1084)] ?_
  decide +kernel

theorem step9873 : Forces 13 101 7 [2,0,0,0,6,1,0,5,0,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9874 : Forces 13 101 7 [2,0,0,0,0,1,6,5,0,0,3,4] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9875 : Forces 13 101 7 [2,0,0,0,0,1,0,5,6,0,3,4] [] Required := by
  refine priced 9999 [(115,p 0x64c524629064c3989a269a3082),(690,p 0x64c52462904c939889e5962882),(229,p 0x64c52462904c939889a4922082),(977,p 0x38a1082)] ?_
  decide +kernel

theorem step9876 : Forces 13 101 7 [2,0,0,0,0,1,0,5,0,6,3,4] [] Required := by
  refine priced 10000 [(111,p 0x3262504c939889e6922082),(445,p 0x32625044839889a6922082),(111,p 0x325a5044839889a4922082),(444,p 0x325a5044839879a4922082),(333,p 0x2a4a5044839879a48e1882),(445,p 0x4a5244839869238e1082),(333,p 0x10840a1082)] ?_
  decide +kernel

theorem step3900 : Forces 13 101 6 [2,0,0,0,0,1,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step9869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9870⟩, step9871⟩, step9872⟩, step9873⟩, True.intro⟩, step9874⟩, True.intro⟩, step9875⟩, step9876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9877 : Forces 13 101 7 [2,0,0,0,0,1,0,0,5,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step99247 : Forces 13 101 10 [2,6,0,0,0,1,0,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step165281 : Forces 13 101 11 [2,6,9,0,0,1,0,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step165282 : Forces 13 101 11 [2,6,9,10,0,1,0,0,5,0,3,4] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step348567 : Forces 13 101 13 [2,6,9,0,10,1,0,0,5,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348568 : Forces 13 101 13 [2,6,9,12,10,1,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step431933 : Forces 13 101 15 [2,6,9,0,10,1,12,0,5,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431934 : Forces 13 101 15 [2,6,9,14,10,1,12,0,5,0,3,4] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step431935 : Forces 13 101 15 [2,6,9,0,10,1,12,14,5,0,3,4] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c52078c41862083102),(2353,p 0xb5282108)] ?_
  decide +kernel

theorem step431936 : Forces 13 101 15 [2,6,9,0,10,1,12,0,5,14,3,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step403597 : Forces 13 101 14 [2,6,9,0,10,1,12,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step431933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431935⟩, True.intro⟩, step431936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348569 : Forces 13 101 13 [2,6,9,0,10,1,12,0,5,0,3,4] [] Required := by
  refine advance 5 7 ?_ step403597
  decide +kernel

theorem step348570 : Forces 13 101 13 [2,6,9,0,10,1,0,12,5,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step348571 : Forces 13 101 13 [2,6,9,0,10,1,0,0,5,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step252517 : Forces 13 101 12 [2,6,9,0,10,1,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step348567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348568⟩, True.intro⟩, True.intro⟩, step348569⟩, step348570⟩, True.intro⟩, step348571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165283 : Forces 13 101 11 [2,6,9,0,10,1,0,0,5,0,3,4] [] Required := by
  refine advance 4 6 ?_ step252517
  decide +kernel

theorem step165284 : Forces 13 101 11 [2,6,9,0,0,1,10,0,5,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e68841842082102)] ?_
  decide +kernel

theorem step165285 : Forces 13 101 11 [2,6,9,0,0,1,0,10,5,0,3,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step165286 : Forces 13 101 11 [2,6,9,0,0,1,0,0,5,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step99248 : Forces 13 101 10 [2,6,9,0,0,1,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step165281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165282⟩, step165283⟩, True.intro⟩, step165284⟩, step165285⟩, True.intro⟩, step165286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99249 : Forces 13 101 10 [2,6,0,9,0,1,0,0,5,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x32629265324e61e394834518820c2),(1,p 0x32629255324e61e39482c418820c2)] ?_
  decide +kernel

theorem step99250 : Forces 13 101 10 [2,6,0,0,9,1,0,0,5,0,3,4] [] Required := by
  refine priced 10001 [(333,p 0x32629265324e612728f34618830c2),(334,p 0x32629265324e612728f34418820c2),(666,p 0x3262924d120e60e728d24318818c2),(667,p 0x18c6)] ?_
  decide +kernel

theorem step99251 : Forces 13 101 10 [2,6,0,0,0,1,9,0,5,0,3,4] [] Required := by
  refine priced 10002 [(222,p 0x32629264941c4a0c4cf34618828c2),(445,p 0x3262924c941c4a0c3cd24418820c2),(222,p 0x3262924c941c4a0c3cd24418818c2),(667,p 0x3262924c941c420c3cd24418818c2),(222,p 0x21081a48e18c4)] ?_
  decide +kernel

theorem step99252 : Forces 13 101 10 [2,6,0,0,0,1,0,9,5,0,3,4] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc44f34618830c2),(2,p 0x3262922d482649cc44d24418820c2)] ?_
  decide +kernel

theorem step99253 : Forces 13 101 10 [2,6,0,0,0,1,0,0,5,9,3,4] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d13c618830c2),(128,p 0xcae59cc45134618830c2),(45,p 0xcaa51cc44f34618830c2),(21,p 0xca241cc44f34418820c2),(12,p 0xca241cc44d24418820c2),(145,p 0xca241cc3cd24418820c2),(762,p 0xaa241cc3cd24418820c2),(21,p 0xaa241cc3cd24318818c2),(157,p 0xaa241cc3cd1c318818c2),(20,p 0x9a241cc3cd1c318818c2),(140,p 0x8a241cc3cd1c318818c2),(66,p 0x8a241cc3491c318818c2),(140,p 0x89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step48647 : Forces 13 101 9 [2,6,0,0,0,1,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step99247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99248⟩, step99249⟩, step99250⟩, True.intro⟩, step99251⟩, step99252⟩, True.intro⟩, step99253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21320 : Forces 13 101 8 [2,6,0,0,0,1,0,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step48647
  decide +kernel

theorem step9878 : Forces 13 101 7 [2,6,0,0,0,1,0,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step21320
  decide +kernel

theorem step9879 : Forces 13 101 7 [2,0,6,0,0,1,0,0,5,0,3,4] [] Required := by
  refine priced 10000 [(78,p 0x64c524ca649cc44d1883162882),(1094,p 0x64c524aa649cc3cd1883122082),(156,p 0x64c5249a239cc3c910830e1882),(78,p 0x5ca52499e39cc34910830e1882),(469,p 0xa52899e39cc18a50e1882)] ?_
  decide +kernel

theorem step9880 : Forces 13 101 7 [2,0,0,6,0,1,0,0,5,0,3,4] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step9881 : Forces 13 101 7 [2,0,0,0,6,1,0,0,5,0,3,4] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9882 : Forces 13 101 7 [2,0,0,0,0,1,6,0,5,0,3,4] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9883 : Forces 13 101 7 [2,0,0,0,0,1,0,6,5,0,3,4] [] Required := by
  refine priced 9999 [(115,p 0x64c524629064c3989a269a3082),(690,p 0x64c52462904c939889e5962882),(229,p 0x64c52462904c939889a4922082),(977,p 0x38a1082)] ?_
  decide +kernel

theorem step9884 : Forces 13 101 7 [2,0,0,0,0,1,0,0,5,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step3901 : Forces 13 101 6 [2,0,0,0,0,1,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step9877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9878⟩, step9879⟩, step9880⟩, step9881⟩, True.intro⟩, step9882⟩, step9883⟩, True.intro⟩, step9884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3902 : Forces 13 101 6 [2,0,0,0,0,1,0,0,0,5,3,4] [] Required := by
  refine priced 10001 [(521,p 0x6594c939889e6922082),(364,p 0x65744839869a4922082),(313,p 0x55344839869a4921882),(260,p 0x4d13c739869248e1882),(1042,p 0x4d13c739869238a1082)] ?_
  decide +kernel

theorem step1341 : Forces 13 101 5 [2,0,0,0,0,1,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step3894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3895⟩, step3896⟩, step3897⟩, step3898⟩, True.intro⟩, step3899⟩, step3900⟩, step3901⟩, step3902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1342 : Forces 13 101 5 [2,0,0,0,0,1,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e5962882),(1,p 0x6596534c839879a4922082),(1,p 0x6594d344739869638e1882)] ?_
  decide +kernel

theorem step3903 : Forces 13 101 6 [2,4,0,0,0,1,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step3904 : Forces 13 101 6 [2,4,5,0,0,1,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(323,p 0x1965965528e62268c41862083102),(161,p 0x1965965324e62268c41862083102),(322,p 0x196574d120e61a48841842082102),(323,p 0xcb2aa6890730d24420c2104),(323,p 0x6575533c73986922106),(161,p 0x6554d33c73986922106),(968,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step21321 : Forces 13 101 8 [2,4,0,5,0,1,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21322 : Forces 13 101 8 [2,4,7,5,0,1,0,0,0,0,0,3] [] Required := by
  refine priced 10002 [(10,p 0xcb2cb2a9473131ca40e51862883142),(147,p 0xcb2cae99273131ca40e51862883142),(10,p 0xcb2cae992731118a40c51862883142),(629,p 0x32cb2ba649cc4462903146),(216,p 0x1965955320e61e3148),(216,p 0x659553448398314a),(245,p 0x6594d13c7398314a),(246,p 0x6574d13c7398314a),(540,p 0x5ad6)] ?_
  decide +kernel

theorem step21323 : Forces 13 101 8 [2,4,0,5,7,1,0,0,0,0,0,3] [] Required := by
  refine priced 10004 [(233,p 0xcb2cb2992730839441c83c618830c2),(542,p 0xcb2cb2992730839439c82c518828c2),(233,p 0xcb2caa992730839439c82c518828c2),(155,p 0x6594d13c739839ca)] ?_
  decide +kernel

theorem step21324 : Forces 13 101 8 [2,4,0,5,0,1,7,0,0,0,0,3] [] Required := by
  refine priced 9996 [(169,p 0xcb2cb2620e310626414844718838c2),(170,p 0xcb2cb2520e29062241483c618830c2),(847,p 0xcb2ca64a0e21061e314824418820c2),(339,p 0x64a5284210)] ?_
  decide +kernel

theorem step21325 : Forces 13 101 8 [2,4,0,5,0,1,0,7,0,0,0,3] [] Required := by
  refine priced 9997 [(476,p 0xcb2c98941528e622414834618830c2),(119,p 0xcb2c96941324e61e314824418820c2),(357,p 0xcb2b94941324e61e314824418820c2),(238,p 0xcb2a92941120e61a314824418820c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step21326 : Forces 13 101 8 [2,4,0,5,0,1,0,0,7,0,0,3] [] Required := by
  refine priced 33 [(1,p 0xcb2629265528e622414834618830c2),(2,p 0xcb2629255324e61e39482c418820c2),(1,p 0xcb2629255320e61a31482c418820c2)] ?_
  decide +kernel

theorem step21327 : Forces 13 101 8 [2,4,0,5,0,1,0,0,0,7,0,3] [] Required := by
  refine priced 10003 [(417,p 0xc98b51965528e622414834618830c2),(833,p 0xc98b51955120e61e314824418820c2),(417,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step48648 : Forces 13 101 9 [2,4,0,5,0,1,0,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48649 : Forces 13 101 9 [2,4,8,5,0,1,0,0,0,0,7,3] [] Required := by
  refine priced 9999 [(106,p 0x32cb299273111ca40c51862883142),(264,p 0x32cb2992731118a40c51862882942),(582,p 0x6594d320e61e3148),(53,p 0x6594d120e61e3148),(318,p 0x194d3448398314a),(952,p 0x174d33c7398314a)] ?_
  decide +kernel

theorem step48650 : Forces 13 101 9 [2,4,0,5,8,1,0,0,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0x32cb2a92730839441c83c618830c2),(385,p 0xba689e39cc)] ?_
  decide +kernel

theorem step48651 : Forces 13 101 9 [2,4,0,5,0,1,8,0,0,0,7,3] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e25061e39482c418820c2),(2,p 0x32caa4a0e21061e394824418820c2),(1,p 0x32aa6420e21061e394824418820c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step99254 : Forces 13 101 10 [2,4,0,5,0,1,0,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99255 : Forces 13 101 10 [2,4,9,5,0,1,0,8,0,0,7,3] [] Required := by
  refine priced 10004 [(556,p 0x1964c4a099273111ca40c51862882942),(1666,p 0xca64a50447398314a),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step99256 : Forces 13 101 10 [2,4,0,5,9,1,0,8,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99257 : Forces 13 101 10 [2,4,0,5,0,1,9,8,0,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99258 : Forces 13 101 10 [2,4,0,5,0,1,0,8,9,0,7,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(416,p 0x19314916a41324e61e314824418820c2),(139,p 0xc94a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step252518 : Forces 13 101 12 [2,4,0,5,0,1,0,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252519 : Forces 13 101 12 [2,4,11,5,0,1,0,8,0,9,7,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step252520 : Forces 13 101 12 [2,4,0,5,11,1,0,8,0,9,7,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step252521 : Forces 13 101 12 [2,4,0,5,0,1,11,8,0,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step252522 : Forces 13 101 12 [2,4,0,5,0,1,0,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165287 : Forces 13 101 11 [2,4,0,5,0,1,0,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step252518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252519⟩, True.intro⟩, step252520⟩, True.intro⟩, step252521⟩, True.intro⟩, step252522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99259 : Forces 13 101 10 [2,4,0,5,0,1,0,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step165287
  decide +kernel

theorem step48652 : Forces 13 101 9 [2,4,0,5,0,1,0,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step99254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99255⟩, True.intro⟩, step99256⟩, True.intro⟩, step99257⟩, True.intro⟩, step99258⟩, step99259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48653 : Forces 13 101 9 [2,4,0,5,0,1,0,0,8,0,7,3] [] Required := by
  refine priced 42 [(2,p 0x32629265528e622394834618830c2),(1,p 0x32629255324e61e394824418820c2),(1,p 0x32629255324e61e314824418820c2),(1,p 0x3262924d120e61e314824418820c2)] ?_
  decide +kernel

theorem step99260 : Forces 13 101 10 [2,4,0,5,0,1,0,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99261 : Forces 13 101 10 [2,4,9,5,0,1,0,0,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step99262 : Forces 13 101 10 [2,4,0,5,9,1,0,0,0,8,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99263 : Forces 13 101 10 [2,4,0,5,0,1,9,0,0,8,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step252523 : Forces 13 101 12 [2,4,0,5,0,1,0,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252524 : Forces 13 101 12 [2,4,11,5,0,1,0,9,0,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step252525 : Forces 13 101 12 [2,4,0,5,11,1,0,9,0,8,7,3] [] Required := by
  refine priced 50 [(3,p 0x64c4a0992730839441c834618830c2),(2,p 0x64c4a0992730839441c82c418820c2)] ?_
  decide +kernel

theorem step403598 : Forces 13 101 14 [2,4,0,5,0,1,11,9,0,8,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403599 : Forces 13 101 14 [2,4,13,5,0,1,11,9,0,8,7,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step403600 : Forces 13 101 14 [2,4,0,5,13,1,11,9,0,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step403601 : Forces 13 101 14 [2,4,0,5,0,1,11,9,13,8,7,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step348572 : Forces 13 101 13 [2,4,0,5,0,1,11,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step403598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403599⟩, True.intro⟩, step403600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252526 : Forces 13 101 12 [2,4,0,5,0,1,11,9,0,8,7,3] [] Required := by
  refine advance 5 7 ?_ step348572
  decide +kernel

theorem step252527 : Forces 13 101 12 [2,4,0,5,0,1,0,9,11,8,7,3] [] Required := by
  refine priced 9996 [(333,p 0x172ce626414834618830c2),(1000,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165288 : Forces 13 101 11 [2,4,0,5,0,1,0,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step252523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252524⟩, True.intro⟩, step252525⟩, True.intro⟩, step252526⟩, True.intro⟩, step252527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99264 : Forces 13 101 10 [2,4,0,5,0,1,0,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step165288
  decide +kernel

theorem step99265 : Forces 13 101 10 [2,4,0,5,0,1,0,0,9,8,7,3] [] Required := by
  refine priced 10002 [(278,p 0x5d324e622394824418820c2),(1389,p 0x55120e61e314824418820c2),(277,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step48654 : Forces 13 101 9 [2,4,0,5,0,1,0,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step99260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99261⟩, True.intro⟩, step99262⟩, True.intro⟩, step99263⟩, step99264⟩, step99265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21328 : Forces 13 101 8 [2,4,0,5,0,1,0,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step48648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48649⟩, True.intro⟩, step48650⟩, True.intro⟩, step48651⟩, step48652⟩, step48653⟩, step48654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9885 : Forces 13 101 7 [2,4,0,5,0,1,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step21321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21322⟩, True.intro⟩, step21323⟩, True.intro⟩, step21324⟩, step21325⟩, step21326⟩, step21327⟩, step21328⟩, True.intro⟩
  decide +kernel

theorem step3905 : Forces 13 101 6 [2,4,0,5,0,1,0,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step9885
  decide +kernel

theorem step3906 : Forces 13 101 6 [2,4,0,0,5,1,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 4 6 6 ?_
  decide +kernel

theorem step3907 : Forces 13 101 6 [2,4,0,0,0,1,5,0,0,0,0,3] [] Required := by
  refine collision 0 2 5 7 6 ?_
  decide +kernel

end Pure13L101
