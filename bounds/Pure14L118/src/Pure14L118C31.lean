import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5821 : Forces 14 118 9 [1,2,0,0,0,0,0,7,0,6,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step5822 : Forces 14 118 9 [1,2,8,0,0,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(59,p 0xd9ab51b35282aaa268c41862083102),(706,p 0xd9ab51729282a9a268a41852082902),(588,p 0xd9ab51529282289a58841842082102),(353,p 0x16b5894a489a294a),(470,p 0x5ad625291a294a),(353,p 0x25291a294a)] ?_
  decide +kernel

theorem step5823 : Forces 14 118 9 [1,2,0,8,0,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step23325 : Forces 14 118 11 [1,2,0,0,8,0,0,7,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23326 : Forces 14 118 11 [1,2,10,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 10001 [(106,p 0x6cd5a8d9a941554931478c41862083102),(320,p 0x6cd5a8c96941544831468a41852082902),(319,p 0x6cd5a8b94941544831468a41852082902),(319,p 0x6cd5a8b94941344831468a41852082902),(1383,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step23327 : Forces 14 118 11 [1,2,0,10,8,0,0,7,0,6,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a9415548314418834618830c2),(357,p 0x6cd5a8d9694154c831439882c518828c2),(178,p 0x6cd5a8a94941344731431882c518820c2),(536,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step43944 : Forces 14 118 12 [1,2,0,0,8,10,0,7,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82899 : Forces 14 118 13 [1,2,11,0,8,10,0,7,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82900 : Forces 14 118 13 [1,2,11,12,8,10,0,7,0,6,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173307 : Forces 14 118 16 [1,2,11,0,8,10,12,7,0,6,0,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173308 : Forces 14 118 16 [1,2,11,15,8,10,12,7,0,6,0,5,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step173309 : Forces 14 118 16 [1,2,11,0,8,10,12,7,15,6,0,5,4] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step173310 : Forces 14 118 16 [1,2,11,0,8,10,12,7,0,6,15,5,4] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step159723 : Forces 14 118 15 [1,2,11,0,8,10,12,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173309⟩, True.intro⟩, step173310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130942 : Forces 14 118 14 [1,2,11,0,8,10,12,7,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step159723
  decide +kernel

theorem step82901 : Forces 14 118 13 [1,2,11,0,8,10,12,7,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step130942
  decide +kernel

theorem step82902 : Forces 14 118 13 [1,2,11,0,8,10,0,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step82903 : Forces 14 118 13 [1,2,11,0,8,10,0,7,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step43945 : Forces 14 118 12 [1,2,11,0,8,10,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82900⟩, True.intro⟩, True.intro⟩, step82901⟩, True.intro⟩, step82902⟩, True.intro⟩, step82903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43946 : Forces 14 118 12 [1,2,0,11,8,10,0,7,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43947 : Forces 14 118 12 [1,2,0,0,8,10,11,7,0,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step43948 : Forces 14 118 12 [1,2,0,0,8,10,0,7,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step43949 : Forces 14 118 12 [1,2,0,0,8,10,0,7,0,6,11,5,4] [] Required := by
  refine priced 9999 [(360,p 0xd9a941528e612729134618830c2),(541,p 0xa94941120e60e728d24418820c2),(90,p 0xa92941120e60e728d1c318818c2),(721,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23328 : Forces 14 118 11 [1,2,0,0,8,10,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43945⟩, step43946⟩, True.intro⟩, True.intro⟩, step43947⟩, True.intro⟩, step43948⟩, True.intro⟩, step43949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43950 : Forces 14 118 12 [1,2,0,0,8,0,10,7,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43951 : Forces 14 118 12 [1,2,11,0,8,0,10,7,0,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step43952 : Forces 14 118 12 [1,2,0,11,8,0,10,7,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step82904 : Forces 14 118 13 [1,2,0,0,8,11,10,7,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130943 : Forces 14 118 14 [1,2,12,0,8,11,10,7,0,6,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130944 : Forces 14 118 14 [1,2,12,13,8,11,10,7,0,6,0,5,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step130945 : Forces 14 118 14 [1,2,12,0,8,11,10,7,13,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step130946 : Forces 14 118 14 [1,2,12,0,8,11,10,7,0,6,13,5,4] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step82905 : Forces 14 118 13 [1,2,12,0,8,11,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step130943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130945⟩, True.intro⟩, step130946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82906 : Forces 14 118 13 [1,2,0,12,8,11,10,7,0,6,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step82907 : Forces 14 118 13 [1,2,0,0,8,11,10,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step82908 : Forces 14 118 13 [1,2,0,0,8,11,10,7,0,6,12,5,4] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step43953 : Forces 14 118 12 [1,2,0,0,8,11,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82905⟩, step82906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82907⟩, True.intro⟩, step82908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43954 : Forces 14 118 12 [1,2,0,0,8,0,10,7,11,6,0,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step43955 : Forces 14 118 12 [1,2,0,0,8,0,10,7,0,6,11,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step23329 : Forces 14 118 11 [1,2,0,0,8,0,10,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43951⟩, step43952⟩, True.intro⟩, step43953⟩, True.intro⟩, True.intro⟩, step43954⟩, True.intro⟩, step43955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23330 : Forces 14 118 11 [1,2,0,0,8,0,0,7,10,6,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682aa92628f34618828c2),(454,p 0x6cd5a86ad22d682aa90628d2c518828c2)] ?_
  decide +kernel

theorem step23331 : Forces 14 118 11 [1,2,0,0,8,0,0,7,0,6,10,5,4] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12482 : Forces 14 118 10 [1,2,0,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23326⟩, step23327⟩, True.intro⟩, step23328⟩, step23329⟩, True.intro⟩, step23330⟩, True.intro⟩, step23331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5824 : Forces 14 118 9 [1,2,0,0,8,0,0,7,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12482
  decide +kernel

theorem step23332 : Forces 14 118 11 [1,2,0,0,0,8,0,7,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step23333 : Forces 14 118 11 [1,2,10,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a8d98941528e62278c41862083102),(869,p 0x6cd5a8a94941120e61e58841842082102),(870,p 0x12948739c294a)] ?_
  decide +kernel

theorem step23334 : Forces 14 118 11 [1,2,0,10,0,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43956 : Forces 14 118 12 [1,2,0,0,10,8,0,7,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82909 : Forces 14 118 13 [1,2,11,0,10,8,0,7,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82910 : Forces 14 118 13 [1,2,11,12,10,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173311 : Forces 14 118 16 [1,2,11,0,10,8,12,7,0,6,0,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173312 : Forces 14 118 16 [1,2,11,15,10,8,12,7,0,6,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step180452 : Forces 14 118 17 [1,2,11,0,10,8,12,7,15,6,0,5,4] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180453 : Forces 14 118 17 [1,2,11,16,10,8,12,7,15,6,0,5,4] [] Required := by
  refine collision 0 5 6 10 40 ?_
  decide +kernel

theorem step180454 : Forces 14 118 17 [1,2,11,0,10,8,12,7,15,6,16,5,4] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step173313 : Forces 14 118 16 [1,2,11,0,10,8,12,7,15,6,0,5,4] [] Required := by
  refine splitGap ?_ step180452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173314 : Forces 14 118 16 [1,2,11,0,10,8,12,7,0,6,15,5,4] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step159724 : Forces 14 118 15 [1,2,11,0,10,8,12,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173313⟩, True.intro⟩, step173314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130947 : Forces 14 118 14 [1,2,11,0,10,8,12,7,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step159724
  decide +kernel

theorem step82911 : Forces 14 118 13 [1,2,11,0,10,8,12,7,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step130947
  decide +kernel

theorem step82912 : Forces 14 118 13 [1,2,11,0,10,8,0,7,12,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step82913 : Forces 14 118 13 [1,2,11,0,10,8,0,7,0,6,12,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step43957 : Forces 14 118 12 [1,2,11,0,10,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82910⟩, True.intro⟩, True.intro⟩, step82911⟩, True.intro⟩, step82912⟩, True.intro⟩, step82913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43958 : Forces 14 118 12 [1,2,0,11,10,8,0,7,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step43959 : Forces 14 118 12 [1,2,0,0,10,8,11,7,0,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step43960 : Forces 14 118 12 [1,2,0,0,10,8,0,7,11,6,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step43961 : Forces 14 118 12 [1,2,0,0,10,8,0,7,0,6,11,5,4] [] Required := by
  refine priced 9999 [(360,p 0xd9a941528e612729134618830c2),(541,p 0xa94941120e60e728d24418820c2),(90,p 0xa92941120e60e728d1c318818c2),(721,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23335 : Forces 14 118 11 [1,2,0,0,10,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43957⟩, step43958⟩, True.intro⟩, True.intro⟩, step43959⟩, True.intro⟩, step43960⟩, True.intro⟩, step43961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23336 : Forces 14 118 11 [1,2,0,0,0,8,10,7,0,6,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(1,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23337 : Forces 14 118 11 [1,2,0,0,0,8,0,7,10,6,0,5,4] [] Required := by
  refine priced 9998 [(86,p 0x6cd5a86ad235682a51cc4cf34618830c2),(259,p 0x6cd5a86ad22d682a51cc44f34618828c2),(86,p 0x366ad435692a49cc44d2c518828c2),(345,p 0x366ad435692a49cc44d2c518820c2),(86,p 0x366ad435692a49cc3cd2c518820c2),(172,p 0x366ad435692a41cc3cd2c518820c2),(173,p 0x2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step23338 : Forces 14 118 11 [1,2,0,0,0,8,0,7,0,6,10,5,4] [] Required := by
  refine priced 10002 [(119,p 0x1b35282e51cc4d134618830c2),(357,p 0x1929282641cc3cd24418820c2),(238,p 0x1729282641cc3cd24418820c2),(357,p 0x1529282641cc3cd24418820c2),(239,p 0x1529282241cc3cd24418820c2),(119,p 0x1529282241cc34d24418820c2),(238,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step12483 : Forces 14 118 10 [1,2,0,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23333⟩, step23334⟩, step23335⟩, True.intro⟩, step23336⟩, True.intro⟩, step23337⟩, True.intro⟩, step23338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5825 : Forces 14 118 9 [1,2,0,0,0,8,0,7,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12483
  decide +kernel

theorem step5826 : Forces 14 118 9 [1,2,0,0,0,0,8,7,0,6,0,5,4] [] Required := by
  refine priced 10002 [(476,p 0xd9ab519292814939344f2c518828c2),(476,p 0xd9ab517292814939144d24418820c2),(477,p 0xd9ab51529281293913cb24418820c2),(476,p 0x294a)] ?_
  decide +kernel

theorem step5827 : Forces 14 118 9 [1,2,0,0,0,0,0,7,8,6,0,5,4] [] Required := by
  refine priced 9998 [(833,p 0xd9ab50d5a45ad055344f34518828c2),(139,p 0x6cd5a86ad25533cb24418820c2),(139,p 0x6ad644f3491c318818c2),(139,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step5828 : Forces 14 118 9 [1,2,0,0,0,0,0,7,0,6,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f34518828c2),(2,p 0x2a52504d13cd24418820c2),(2,p 0x264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step2446 : Forces 14 118 8 [1,2,0,0,0,0,0,7,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step5821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5822⟩, step5823⟩, step5824⟩, step5825⟩, step5826⟩, True.intro⟩, step5827⟩, True.intro⟩, step5828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2447 : Forces 14 118 8 [1,2,0,0,0,0,0,0,7,6,0,5,4] [] Required := by
  refine priced 10004 [(145,p 0x1b356a1ab49b5554cf34518828c2),(578,p 0x1b356a1ab49755344f34518828c2),(144,p 0x1b356a1ab49755344d34518828c2),(116,p 0x1b356a1ab4954d13cb24418820c2),(29,p 0x2678e63091c318818c2),(433,p 0x3c631818c6)] ?_
  decide +kernel

theorem step2448 : Forces 14 118 8 [1,2,0,0,0,0,0,0,0,6,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x6d755344f34518828c2),(2,p 0x5554d13cd24418820c2),(2,p 0x4d344f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
