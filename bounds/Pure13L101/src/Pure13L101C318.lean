import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5215 : Forces 13 101 7 [1,0,0,0,0,2,0,5,0,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step5216 : Forces 13 101 7 [1,6,0,0,0,2,0,5,0,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step26395 : Forces 13 101 9 [1,0,6,0,0,2,0,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step110038 : Forces 13 101 11 [1,8,6,0,0,2,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110039 : Forces 13 101 11 [1,8,6,10,0,2,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step176952 : Forces 13 101 12 [1,8,6,0,10,2,0,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step176953 : Forces 13 101 12 [1,8,6,11,10,2,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step176954 : Forces 13 101 12 [1,8,6,0,10,2,11,5,0,0,3,4] [] Required := by
  refine priced 9998 [(588,p 0xcb26250252712930949478c41862083102),(588,p 0x194c94a02908),(1177,p 0x174c94a02108)] ?_
  decide +kernel

theorem step176955 : Forces 13 101 12 [1,8,6,0,10,2,0,5,11,0,3,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730839468c41842082102)] ?_
  decide +kernel

theorem step176956 : Forces 13 101 12 [1,8,6,0,10,2,0,5,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step110040 : Forces 13 101 11 [1,8,6,0,10,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step176952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176953⟩, True.intro⟩, True.intro⟩, step176954⟩, True.intro⟩, step176955⟩, step176956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110041 : Forces 13 101 11 [1,8,6,0,0,2,10,5,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step110042 : Forces 13 101 11 [1,8,6,0,0,2,0,5,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step110043 : Forces 13 101 11 [1,8,6,0,0,2,0,5,0,10,3,4] [] Required := by
  refine priced 2 [(1,p 0x264a503c73986922106)] ?_
  decide +kernel

theorem step57746 : Forces 13 101 10 [1,8,6,0,0,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step110038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110039⟩, step110040⟩, True.intro⟩, step110041⟩, True.intro⟩, step110042⟩, step110043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26396 : Forces 13 101 9 [1,8,6,0,0,2,0,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step57746
  decide +kernel

theorem step26397 : Forces 13 101 9 [1,0,6,8,0,2,0,5,0,0,3,4] [] Required := by
  refine priced 10002 [(66,p 0x32c98941930e626414820a31a3082),(33,p 0x32c98941324e62241481ca31a3082),(792,p 0x32c96941324e61e314818a3122082),(710,p 0x194c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step57747 : Forces 13 101 10 [1,0,6,0,8,2,0,5,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step57748 : Forces 13 101 10 [1,9,6,0,8,2,0,5,0,0,3,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57749 : Forces 13 101 10 [1,0,6,9,8,2,0,5,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step57750 : Forces 13 101 10 [1,0,6,0,8,2,9,5,0,0,3,4] [] Required := by
  refine priced 10001 [(763,p 0x1964c4a04a4e252612928f1883162882),(254,p 0x32b94940d14830e1882),(169,p 0xca64a5014840e1882),(1102,p 0x294a0a1082)] ?_
  decide +kernel

theorem step57751 : Forces 13 101 10 [1,0,6,0,8,2,0,5,9,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step57752 : Forces 13 101 10 [1,0,6,0,8,2,0,5,0,9,3,4] [] Required := by
  refine priced 10002 [(455,p 0xc98941324e610728d1883122082),(519,p 0xc96941120e610728d1883122082),(390,p 0xa92941120e60e728d10830e1882),(649,p 0x25291e39cc10840e1882)] ?_
  decide +kernel

theorem step26398 : Forces 13 101 9 [1,0,6,0,8,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step57747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57748⟩, True.intro⟩, step57749⟩, True.intro⟩, True.intro⟩, step57750⟩, True.intro⟩, step57751⟩, step57752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26399 : Forces 13 101 9 [1,0,6,0,0,2,8,5,0,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x32c96940949c4a4c44f1883122082),(1,p 0x324a5234910830e1882)] ?_
  decide +kernel

theorem step26400 : Forces 13 101 9 [1,0,6,0,0,2,0,5,8,0,3,4] [] Required := by
  refine priced 10000 [(417,p 0x32629231482649cc4cd1883122082),(416,p 0x3262922d482649cc44d1883122082),(417,p 0x32629229482649cc3cd1883122082)] ?_
  decide +kernel

theorem step26401 : Forces 13 101 9 [1,0,6,0,0,2,0,5,0,8,3,4] [] Required := by
  refine priced 10001 [(1000,p 0x192d282241cc44d1883122082),(667,p 0x1725282241cc34910830e1882),(333,p 0x25292241cc34910830e1882)] ?_
  decide +kernel

theorem step11998 : Forces 13 101 8 [1,0,6,0,0,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step26395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26396⟩, True.intro⟩, step26397⟩, step26398⟩, True.intro⟩, step26399⟩, True.intro⟩, step26400⟩, step26401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5217 : Forces 13 101 7 [1,0,6,0,0,2,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11998
  decide +kernel

theorem step26402 : Forces 13 101 9 [1,0,0,6,0,2,0,5,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step110044 : Forces 13 101 11 [1,8,0,6,0,2,0,5,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110045 : Forces 13 101 11 [1,8,10,6,0,2,0,5,0,0,3,4] [] Required := by
  refine priced 10000 [(833,p 0x6592d282649cc4462903146),(834,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step110046 : Forces 13 101 11 [1,8,0,6,10,2,0,5,0,0,3,4] [] Required := by
  refine priced 9998 [(833,p 0x1964c4a0992730839441c834618830c2),(417,p 0x1725291e39cc),(417,p 0x5c94a439ce),(416,p 0x5494a439ce),(417,p 0x2a4a52)] ?_
  decide +kernel

theorem step176957 : Forces 13 101 12 [1,8,0,6,0,2,10,5,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step176958 : Forces 13 101 12 [1,8,11,6,0,2,10,5,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step176959 : Forces 13 101 12 [1,8,0,6,11,2,10,5,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step176960 : Forces 13 101 12 [1,8,0,6,0,2,10,5,11,0,3,4] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step354853 : Forces 13 101 14 [1,8,0,6,0,2,10,5,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354854 : Forces 13 101 14 [1,8,13,6,0,2,10,5,0,11,3,4] [] Required := by
  refine priced 73 [(3,p 0x326250312718931320a40e51862883142),(1,p 0x1325281e3148),(10,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step354855 : Forces 13 101 14 [1,8,0,6,13,2,10,5,0,11,3,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step354856 : Forces 13 101 14 [1,8,0,6,0,2,10,5,13,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step264878 : Forces 13 101 13 [1,8,0,6,0,2,10,5,0,11,3,4] [] Required := by
  refine splitGap ?_ step354853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354854⟩, True.intro⟩, step354855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176961 : Forces 13 101 12 [1,8,0,6,0,2,10,5,0,11,3,4] [] Required := by
  refine advance 5 7 ?_ step264878
  decide +kernel

theorem step110047 : Forces 13 101 11 [1,8,0,6,0,2,10,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step176957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176958⟩, True.intro⟩, step176959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176960⟩, step176961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110048 : Forces 13 101 11 [1,8,0,6,0,2,0,5,10,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394834418820c2)] ?_
  decide +kernel

theorem step176962 : Forces 13 101 12 [1,8,0,6,0,2,0,5,0,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176963 : Forces 13 101 12 [1,8,11,6,0,2,0,5,0,10,3,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step176964 : Forces 13 101 12 [1,8,0,6,11,2,0,5,0,10,3,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step176965 : Forces 13 101 12 [1,8,0,6,0,2,11,5,0,10,3,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step176966 : Forces 13 101 12 [1,8,0,6,0,2,0,5,11,10,3,4] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110049 : Forces 13 101 11 [1,8,0,6,0,2,0,5,0,10,3,4] [] Required := by
  refine splitGap ?_ step176962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176963⟩, True.intro⟩, step176964⟩, True.intro⟩, step176965⟩, True.intro⟩, step176966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57753 : Forces 13 101 10 [1,8,0,6,0,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step110044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110045⟩, True.intro⟩, step110046⟩, True.intro⟩, step110047⟩, True.intro⟩, step110048⟩, step110049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26403 : Forces 13 101 9 [1,8,0,6,0,2,0,5,0,0,3,4] [] Required := by
  refine advance 0 2 ?_ step57753
  decide +kernel

theorem step26404 : Forces 13 101 9 [1,0,8,6,0,2,0,5,0,0,3,4] [] Required := by
  refine priced 10002 [(66,p 0x32c98941930e626414820a31a3082),(33,p 0x32c98941324e62241481ca31a3082),(792,p 0x32c96941324e61e314818a3122082),(710,p 0x194c94a0890730d18a4122082)] ?_
  decide +kernel

theorem step26405 : Forces 13 101 9 [1,0,0,6,8,2,0,5,0,0,3,4] [] Required := by
  refine priced 10001 [(217,p 0x32c98941324e610728839069a3082),(435,p 0x32c98941324e61072883906962882),(218,p 0x32c96941324e61072873905922082),(217,p 0x32c96941120e61072873905922082)] ?_
  decide +kernel

theorem step26406 : Forces 13 101 9 [1,0,0,6,0,2,8,5,0,0,3,4] [] Required := by
  refine priced 10007 [(556,p 0x32c98940c49c624c4c829089a3082),(555,p 0xc92948529448e1882)] ?_
  decide +kernel

theorem step26407 : Forces 13 101 9 [1,0,0,6,0,2,0,5,8,0,3,4] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc4472906922082),(1,p 0x3262922d482649cc4472906922082),(1,p 0x3262922d482649cc3c62906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step57754 : Forces 13 101 10 [1,0,0,6,0,2,0,5,0,8,3,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step264879 : Forces 13 101 13 [1,9,0,6,0,2,0,5,0,8,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step264880 : Forces 13 101 13 [1,9,12,6,0,2,0,5,0,8,3,4] [] Required := by
  refine priced 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step264881 : Forces 13 101 13 [1,9,0,6,12,2,0,5,0,8,3,4] [] Required := by
  refine priced 33 [(1,p 0x64c4a0b94730839441c83c618830c2),(1,p 0x64c4a0992730839441c834618830c2),(1,p 0x64c4a0992730839439c834418820c2)] ?_
  decide +kernel

theorem step354857 : Forces 13 101 14 [1,9,0,6,0,2,12,5,0,8,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354858 : Forces 13 101 14 [1,9,13,6,0,2,12,5,0,8,3,4] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step354859 : Forces 13 101 14 [1,9,0,6,13,2,12,5,0,8,3,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step354860 : Forces 13 101 14 [1,9,0,6,0,2,12,5,13,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step264882 : Forces 13 101 13 [1,9,0,6,0,2,12,5,0,8,3,4] [] Required := by
  refine splitGap ?_ step354857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354858⟩, True.intro⟩, step354859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264883 : Forces 13 101 13 [1,9,0,6,0,2,0,5,12,8,3,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step176967 : Forces 13 101 12 [1,9,0,6,0,2,0,5,0,8,3,4] [] Required := by
  refine splitGap ?_ step264879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264880⟩, True.intro⟩, step264881⟩, True.intro⟩, step264882⟩, True.intro⟩, step264883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110050 : Forces 13 101 11 [1,9,0,6,0,2,0,5,0,8,3,4] [] Required := by
  refine advance 9 11 ?_ step176967
  decide +kernel

theorem step57755 : Forces 13 101 10 [1,9,0,6,0,2,0,5,0,8,3,4] [] Required := by
  refine advance 0 2 ?_ step110050
  decide +kernel

theorem step57756 : Forces 13 101 10 [1,0,9,6,0,2,0,5,0,8,3,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step57757 : Forces 13 101 10 [1,0,0,6,9,2,0,5,0,8,3,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step57758 : Forces 13 101 10 [1,0,0,6,0,2,9,5,0,8,3,4] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step57759 : Forces 13 101 10 [1,0,0,6,0,2,0,5,9,8,3,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26408 : Forces 13 101 9 [1,0,0,6,0,2,0,5,0,8,3,4] [] Required := by
  refine splitGap ?_ step57754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57755⟩, step57756⟩, True.intro⟩, step57757⟩, True.intro⟩, step57758⟩, True.intro⟩, step57759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11999 : Forces 13 101 8 [1,0,0,6,0,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step26402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26403⟩, step26404⟩, True.intro⟩, step26405⟩, True.intro⟩, step26406⟩, True.intro⟩, step26407⟩, step26408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5218 : Forces 13 101 7 [1,0,0,6,0,2,0,5,0,0,3,4] [] Required := by
  refine advance 10 12 ?_ step11999
  decide +kernel

theorem step5219 : Forces 13 101 7 [1,0,0,0,6,2,0,5,0,0,3,4] [] Required := by
  refine priced 10001 [(426,p 0x65931282a49cc24e52269a3082),(212,p 0x65931282649cc24e51e6962882),(213,p 0x6592d282641cc20e51a58e1882),(213,p 0x65725282241cc20e51a38e1882),(1064,p 0xa52838a1082),(106,p 0xa1082)] ?_
  decide +kernel

theorem step5220 : Forces 13 101 7 [1,0,0,0,0,2,6,5,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x659312818938c4989a689a3082),(476,p 0x194c94a069648e1882),(477,p 0x1925291238e1882)] ?_
  decide +kernel

theorem step5221 : Forces 13 101 7 [1,0,0,0,0,2,0,5,6,0,3,4] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step26409 : Forces 13 101 9 [1,0,0,0,0,2,0,5,0,6,3,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step26410 : Forces 13 101 9 [1,8,0,0,0,2,0,5,0,6,3,4] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step26411 : Forces 13 101 9 [1,0,8,0,0,2,0,5,0,6,3,4] [] Required := by
  refine priced 10001 [(1000,p 0x192d282241cc44d1883122082),(667,p 0x1725282241cc34910830e1882),(333,p 0x25292241cc34910830e1882)] ?_
  decide +kernel

theorem step26412 : Forces 13 101 9 [1,0,0,8,0,2,0,5,0,6,3,4] [] Required := by
  refine priced 9998 [(769,p 0x1931282649cc4472906922082),(769,p 0x1525282241cc34629048e1882),(770,p 0x38a1082),(384,p 0xa1082)] ?_
  decide +kernel

theorem step26413 : Forces 13 101 9 [1,0,0,0,8,2,0,5,0,6,3,4] [] Required := by
  refine priced 10 [(1,p 0x1931282649cc20e5226922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step26414 : Forces 13 101 9 [1,0,0,0,0,2,8,5,0,6,3,4] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step26415 : Forces 13 101 9 [1,0,0,0,0,2,0,5,8,6,3,4] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step12000 : Forces 13 101 8 [1,0,0,0,0,2,0,5,0,6,3,4] [] Required := by
  refine splitGap ?_ step26409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26410⟩, step26411⟩, step26412⟩, step26413⟩, True.intro⟩, step26414⟩, True.intro⟩, step26415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5222 : Forces 13 101 7 [1,0,0,0,0,2,0,5,0,6,3,4] [] Required := by
  refine advance 10 12 ?_ step12000
  decide +kernel

theorem step1957 : Forces 13 101 6 [1,0,0,0,0,2,0,5,0,0,3,4] [] Required := by
  refine splitGap ?_ step5215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5216⟩, step5217⟩, step5218⟩, step5219⟩, True.intro⟩, step5220⟩, True.intro⟩, step5221⟩, step5222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5223 : Forces 13 101 7 [1,0,0,0,0,2,0,0,5,0,3,4] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step5224 : Forces 13 101 7 [1,6,0,0,0,2,0,0,5,0,3,4] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step26416 : Forces 13 101 9 [1,0,6,0,0,2,0,0,5,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step110051 : Forces 13 101 11 [1,8,6,0,0,2,0,0,5,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step110052 : Forces 13 101 11 [1,8,6,10,0,2,0,0,5,0,3,4] [] Required := by
  refine priced 5000 [(128,p 0x1931493299273111ca40c51862883142),(385,p 0x64c524ba649cc3c62903146),(128,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step176968 : Forces 13 101 12 [1,8,6,0,10,2,0,0,5,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176969 : Forces 13 101 12 [1,8,6,11,10,2,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step176970 : Forces 13 101 12 [1,8,6,0,10,2,11,0,5,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step176971 : Forces 13 101 12 [1,8,6,0,10,2,0,11,5,0,3,4] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520992730839468c41842082102)] ?_
  decide +kernel

theorem step176972 : Forces 13 101 12 [1,8,6,0,10,2,0,0,5,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step110053 : Forces 13 101 11 [1,8,6,0,10,2,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step176968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176969⟩, True.intro⟩, True.intro⟩, step176970⟩, step176971⟩, True.intro⟩, step176972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176973 : Forces 13 101 12 [1,8,6,0,0,2,10,0,5,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step176974 : Forces 13 101 12 [1,8,6,11,0,2,10,0,5,0,3,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(833,p 0x9420314a)] ?_
  decide +kernel

theorem step176975 : Forces 13 101 12 [1,8,6,0,11,2,10,0,5,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step176976 : Forces 13 101 12 [1,8,6,0,0,2,10,11,5,0,3,4] [] Required := by
  refine priced 10002 [(1389,p 0x1931491e68841842082102),(278,p 0x64c5247922106),(1111,p 0x1a2108)] ?_
  decide +kernel

theorem step176977 : Forces 13 101 12 [1,8,6,0,0,2,10,0,5,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step110054 : Forces 13 101 11 [1,8,6,0,0,2,10,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step176973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176974⟩, step176975⟩, True.intro⟩, True.intro⟩, step176976⟩, True.intro⟩, step176977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110055 : Forces 13 101 11 [1,8,6,0,0,2,0,10,5,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step110056 : Forces 13 101 11 [1,8,6,0,0,2,0,0,5,10,3,4] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step57760 : Forces 13 101 10 [1,8,6,0,0,2,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step110051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110052⟩, step110053⟩, True.intro⟩, step110054⟩, step110055⟩, True.intro⟩, step110056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26417 : Forces 13 101 9 [1,8,6,0,0,2,0,0,5,0,3,4] [] Required := by
  refine advance 0 2 ?_ step57760
  decide +kernel

theorem step26418 : Forces 13 101 9 [1,0,6,8,0,2,0,0,5,0,3,4] [] Required := by
  refine priced 10000 [(108,p 0x32629265324e61e394818a31a3082),(322,p 0x3262925d324e61e394818a3122082),(215,p 0x3262925d324e61e314818a3122082),(323,p 0x3262924d324e61e314818a3122082),(107,p 0x3262924d324e61a314818a3122082),(430,p 0x192d4926990730d18a4122082)] ?_
  decide +kernel

theorem step57761 : Forces 13 101 10 [1,0,6,0,8,2,0,0,5,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step57762 : Forces 13 101 10 [1,9,6,0,8,2,0,0,5,0,3,4] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step57763 : Forces 13 101 10 [1,0,6,9,8,2,0,0,5,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step57764 : Forces 13 101 10 [1,0,6,0,8,2,9,0,5,0,3,4] [] Required := by
  refine priced 16 [(1,p 0x19314932520e250612828f1c83162882),(1,p 0x64c524992838b14830e1882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step57765 : Forces 13 101 10 [1,0,6,0,8,2,0,9,5,0,3,4] [] Required := by
  refine priced 9998 [(238,p 0x19314918a41724e612728d18831a3082),(476,p 0x19314918a41724e612728d1883162882),(238,p 0x19314918a41324e612728d1883162882),(953,p 0xa1082)] ?_
  decide +kernel

theorem step57766 : Forces 13 101 10 [1,0,6,0,8,2,0,0,5,9,3,4] [] Required := by
  refine priced 10001 [(1071,p 0x55120e610728d18830e1882),(715,p 0x4d11ce60e728d14830e1882),(714,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step26419 : Forces 13 101 9 [1,0,6,0,8,2,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step57761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step57762⟩, True.intro⟩, step57763⟩, True.intro⟩, True.intro⟩, step57764⟩, step57765⟩, True.intro⟩, step57766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26420 : Forces 13 101 9 [1,0,6,0,0,2,8,0,5,0,3,4] [] Required := by
  refine priced 10002 [(417,p 0x32629254941c4a0c44d1883122082),(833,p 0x3262924c941c4a0c3cd1483122082),(417,p 0x325a924c841c420c3c910830e1882),(208,p 0x18a50a1082),(208,p 0xa1082)] ?_
  decide +kernel

theorem step26421 : Forces 13 101 9 [1,0,6,0,0,2,0,8,5,0,3,4] [] Required := by
  refine priced 10000 [(417,p 0x32629231482649cc4cd1883122082),(416,p 0x3262922d482649cc44d1883122082),(417,p 0x32629229482649cc3cd1883122082)] ?_
  decide +kernel

theorem step26422 : Forces 13 101 9 [1,0,6,0,0,2,0,0,5,8,3,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step12001 : Forces 13 101 8 [1,0,6,0,0,2,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step26416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26417⟩, True.intro⟩, step26418⟩, step26419⟩, True.intro⟩, step26420⟩, step26421⟩, True.intro⟩, step26422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5225 : Forces 13 101 7 [1,0,6,0,0,2,0,0,5,0,3,4] [] Required := by
  refine advance 10 12 ?_ step12001
  decide +kernel

theorem step5226 : Forces 13 101 7 [1,0,0,6,0,2,0,0,5,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5227 : Forces 13 101 7 [1,0,0,0,6,2,0,0,5,0,3,4] [] Required := by
  refine priced 9999 [(769,p 0x64c524ca649cc24e51e6962882),(513,p 0x64c5249a239cc1ce51a38e1882),(256,p 0x739c38a1082),(513,p 0x38a1082),(128,p 0xa1082)] ?_
  decide +kernel

theorem step5228 : Forces 13 101 7 [1,0,0,0,0,2,6,0,5,0,3,4] [] Required := by
  refine priced 50 [(2,p 0x64c524a92838941889e5922082),(4,p 0x64c524992838941879a4922082),(1,p 0x64c524992838841879a4922082),(1,p 0x64c524992838841879a48e1882),(2,p 0x629438a1082)] ?_
  decide +kernel

theorem step5229 : Forces 13 101 7 [1,0,0,0,0,2,0,6,5,0,3,4] [] Required := by
  refine priced 80 [(1,p 0x64c524629064b3989a679a3082),(1,p 0x64c52462905ca3989a269a3082),(6,p 0x64c52462904c939889a6922082),(2,p 0x1238a1082),(5,p 0x38a1082),(2,p 0xa1082)] ?_
  decide +kernel

theorem step5230 : Forces 13 101 7 [1,0,0,0,0,2,0,0,5,6,3,4] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step1958 : Forces 13 101 6 [1,0,0,0,0,2,0,0,5,0,3,4] [] Required := by
  refine splitGap ?_ step5223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5224⟩, step5225⟩, step5226⟩, step5227⟩, True.intro⟩, step5228⟩, step5229⟩, True.intro⟩, step5230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1959 : Forces 13 101 6 [1,0,0,0,0,2,0,0,0,5,3,4] [] Required := by
  refine priced 10002 [(195,p 0x6594c939889e6922082),(65,p 0x65944839879e6922082),(65,p 0x65944839879a5922082),(65,p 0x65744839879a5922082),(714,p 0x65744839879a4922082),(260,p 0x5d344839879a48e1882),(259,p 0x55144839869648e1882),(650,p 0x113c739869238a1082)] ?_
  decide +kernel

theorem step603 : Forces 13 101 5 [1,0,0,0,0,2,0,0,0,0,0,3] [4] Required := by
  refine priced 18 [(1,p 0x6596594c939889e5962882),(1,p 0x6596534c839879a4922082),(1,p 0x6594d344739869638e1882)] ?_
  decide +kernel

theorem step5231 : Forces 13 101 7 [1,4,0,0,0,2,0,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step12002 : Forces 13 101 8 [1,4,6,0,0,2,0,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62278a41852082902),(1,p 0x196594d320e61e68841842082102),(1,p 0x196534d11ce61a2908)] ?_
  decide +kernel

theorem step12003 : Forces 13 101 8 [1,4,6,7,0,2,0,0,0,0,0,3] [] Required := by
  refine priced 9998 [(86,p 0xcb2caa992731120a40e51872883942),(173,p 0x32cb2aa649cc3c62903146),(172,p 0x1965955320e61e3148),(172,p 0x1965755320e61e3148),(345,p 0x1965555120e61a3148),(345,p 0x196554d120e61a3148),(948,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step12004 : Forces 13 101 8 [1,4,6,0,7,2,0,0,0,0,0,3] [] Required := by
  refine priced 9999 [(364,p 0xcb2cb2a94730939478c41862083102),(363,p 0xcb2cb2992730839468c41862083102),(909,p 0xcae9a278e73073942108),(728,p 0x32aa64210)] ?_
  decide +kernel

theorem step12005 : Forces 13 101 8 [1,4,6,0,0,2,7,0,0,0,0,3] [] Required := by
  refine priced 10002 [(182,p 0xcb2cb2520e29062678e41862083102),(182,p 0xcb2baa4a0e25061e68841842082102),(1272,p 0xcb2aa6420e21061e48841842082102),(1273,p 0x1955321081a2108)] ?_
  decide +kernel

theorem step26423 : Forces 13 101 9 [1,4,6,0,0,2,0,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step26424 : Forces 13 101 9 [1,4,6,8,0,2,0,7,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26425 : Forces 13 101 9 [1,4,6,0,8,2,0,7,0,0,0,3] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step26426 : Forces 13 101 9 [1,4,6,0,0,2,8,7,0,0,0,3] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step26427 : Forces 13 101 9 [1,4,6,0,0,2,0,7,8,0,0,3] [] Required := by
  refine priced 10004 [(417,p 0x659314918a41524e62268c41862083102),(833,p 0x659294914a41120e61a48841842082102),(1250,p 0xc94a50f1ce61a2108),(417,p 0x3252941ce71a2108)] ?_
  decide +kernel

theorem step57767 : Forces 13 101 10 [1,4,6,0,0,2,0,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step57768 : Forces 13 101 10 [1,4,6,9,0,2,0,7,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57769 : Forces 13 101 10 [1,4,6,0,9,2,0,7,0,8,0,3] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step57770 : Forces 13 101 10 [1,4,6,0,0,2,9,7,0,8,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step57771 : Forces 13 101 10 [1,4,6,0,0,2,0,7,9,8,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step57772 : Forces 13 101 10 [1,4,6,0,0,2,0,7,0,8,9,3] [] Required := by
  refine priced 4 [(1,p 0x2a4a503c73986922106),(1,p 0x4a523c73986922106)] ?_
  decide +kernel

theorem step26428 : Forces 13 101 9 [1,4,6,0,0,2,0,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step57767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57768⟩, step57769⟩, True.intro⟩, step57770⟩, True.intro⟩, step57771⟩, True.intro⟩, step57772⟩, True.intro⟩
  decide +kernel

theorem step26429 : Forces 13 101 9 [1,4,6,0,0,2,0,7,0,0,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12006 : Forces 13 101 8 [1,4,6,0,0,2,0,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step26423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26424⟩, step26425⟩, True.intro⟩, step26426⟩, True.intro⟩, step26427⟩, step26428⟩, step26429⟩, True.intro⟩
  decide +kernel

theorem step12007 : Forces 13 101 8 [1,4,6,0,0,2,0,0,7,0,0,3] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step26430 : Forces 13 101 9 [1,4,6,0,0,2,0,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step26431 : Forces 13 101 9 [1,4,6,8,0,2,0,0,0,7,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step26432 : Forces 13 101 9 [1,4,6,0,8,2,0,0,0,7,0,3] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step26433 : Forces 13 101 9 [1,4,6,0,0,2,8,0,0,7,0,3] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step57773 : Forces 13 101 10 [1,4,6,0,0,2,0,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step57774 : Forces 13 101 10 [1,4,6,9,0,2,0,8,0,7,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57775 : Forces 13 101 10 [1,4,6,0,9,2,0,8,0,7,0,3] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step57776 : Forces 13 101 10 [1,4,6,0,0,2,9,8,0,7,0,3] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step57777 : Forces 13 101 10 [1,4,6,0,0,2,0,8,9,7,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step57778 : Forces 13 101 10 [1,4,6,0,0,2,0,8,0,7,9,3] [] Required := by
  refine priced 4 [(1,p 0x2a4a503c73986922106),(1,p 0x4a523c73986922106)] ?_
  decide +kernel

theorem step26434 : Forces 13 101 9 [1,4,6,0,0,2,0,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step57773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57774⟩, step57775⟩, True.intro⟩, step57776⟩, True.intro⟩, step57777⟩, True.intro⟩, step57778⟩, True.intro⟩
  decide +kernel

theorem step26435 : Forces 13 101 9 [1,4,6,0,0,2,0,0,8,7,0,3] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d265528e62278c41862083102),(2,p 0x64c5a862d255324e61e68a41842082102),(3,p 0xc98b5133c73986922106),(1,p 0x16b5913c7398314a)] ?_
  decide +kernel

theorem step26436 : Forces 13 101 9 [1,4,6,0,0,2,0,0,0,7,8,3] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step12008 : Forces 13 101 8 [1,4,6,0,0,2,0,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step26430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26431⟩, step26432⟩, True.intro⟩, step26433⟩, step26434⟩, step26435⟩, True.intro⟩, step26436⟩, True.intro⟩
  decide +kernel

theorem step12009 : Forces 13 101 8 [1,4,6,0,0,2,0,0,0,0,7,3] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step5232 : Forces 13 101 7 [1,4,6,0,0,2,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step12002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12003⟩, step12004⟩, True.intro⟩, step12005⟩, step12006⟩, step12007⟩, step12008⟩, step12009⟩, True.intro⟩
  decide +kernel

end Pure13L101
