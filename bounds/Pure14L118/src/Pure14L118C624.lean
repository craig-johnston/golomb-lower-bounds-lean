import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9400 : Forces 14 118 9 [1,4,0,0,0,0,3,0,6,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step34912 : Forces 14 118 11 [1,4,8,0,0,0,3,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step34913 : Forces 14 118 11 [1,4,8,10,0,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step66476 : Forces 14 118 12 [1,4,8,0,10,0,3,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66477 : Forces 14 118 12 [1,4,8,11,10,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step66478 : Forces 14 118 12 [1,4,8,0,10,11,3,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(476,p 0x36d9aa495290712830941478c41852082902),(953,p 0x1b5ca524992838841858841842082102),(476,p 0x5ca5284210),(1428,p 0x2e5294),(477,p 0x5294)] ?_
  decide +kernel

theorem step66479 : Forces 14 118 12 [1,4,8,0,10,0,3,11,6,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x36d96a48a520528e4c831468a41852082902),(1,p 0x5ca528318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step66480 : Forces 14 118 12 [1,4,8,0,10,0,3,0,6,11,0,7,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad435692a520e4c831478a41852082902),(477,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step168133 : Forces 14 118 15 [1,4,8,0,10,0,3,0,6,0,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step168134 : Forces 14 118 15 [1,4,8,14,10,0,3,0,6,0,11,7,2] [] Required := by
  refine priced 9 [(1,p 0xd96a493250722398a),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step177666 : Forces 14 118 16 [1,4,8,0,10,14,3,0,6,0,11,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step177667 : Forces 14 118 16 [1,4,8,15,10,14,3,0,6,0,11,7,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step177668 : Forces 14 118 16 [1,4,8,0,10,14,3,15,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step183258 : Forces 14 118 17 [1,4,8,0,10,14,3,0,6,15,11,7,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step183259 : Forces 14 118 17 [1,4,8,16,10,14,3,0,6,15,11,7,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step183260 : Forces 14 118 17 [1,4,8,0,10,14,3,16,6,15,11,7,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step177669 : Forces 14 118 16 [1,4,8,0,10,14,3,0,6,15,11,7,2] [] Required := by
  refine splitGap ?_ step183258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168135 : Forces 14 118 15 [1,4,8,0,10,14,3,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step177666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177668⟩, True.intro⟩, step177669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168136 : Forces 14 118 15 [1,4,8,0,10,0,3,14,6,0,11,7,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step168137 : Forces 14 118 15 [1,4,8,0,10,0,3,0,6,14,11,7,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step150394 : Forces 14 118 14 [1,4,8,0,10,0,3,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step168133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168134⟩, True.intro⟩, step168135⟩, True.intro⟩, step168136⟩, True.intro⟩, step168137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113062 : Forces 14 118 13 [1,4,8,0,10,0,3,0,6,0,11,7,2] [] Required := by
  refine advance 0 3 ?_ step150394
  decide +kernel

theorem step66481 : Forces 14 118 12 [1,4,8,0,10,0,3,0,6,0,11,7,2] [] Required := by
  refine advance 1 3 ?_ step113062
  decide +kernel

theorem step34914 : Forces 14 118 11 [1,4,8,0,10,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step66476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66477⟩, True.intro⟩, step66478⟩, True.intro⟩, step66479⟩, True.intro⟩, step66480⟩, step66481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34915 : Forces 14 118 11 [1,4,8,0,0,10,3,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step34916 : Forces 14 118 11 [1,4,8,0,0,0,3,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step34917 : Forces 14 118 11 [1,4,8,0,0,0,3,0,6,10,0,7,2] [] Required := by
  refine priced 10002 [(645,p 0x6cd5a86ad254a41c99e78a41852082902),(323,p 0x6cd5a862d254a41c89e58a41842082102),(322,p 0x5ad64c941c7962108),(1291,p 0x16b5884207962108)] ?_
  decide +kernel

theorem step34918 : Forces 14 118 11 [1,4,8,0,0,0,3,0,6,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x365a924c941c89e58841842082102),(1,p 0x2e52924c941c79e58841842082102),(1,p 0x2a529244841c7962108)] ?_
  decide +kernel

theorem step18543 : Forces 14 118 10 [1,4,8,0,0,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34913⟩, step34914⟩, step34915⟩, True.intro⟩, step34916⟩, True.intro⟩, step34917⟩, step34918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9401 : Forces 14 118 9 [1,4,8,0,0,0,3,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18543
  decide +kernel

theorem step34919 : Forces 14 118 11 [1,4,0,8,0,0,3,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step34920 : Forces 14 118 11 [1,4,10,8,0,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step34921 : Forces 14 118 11 [1,4,0,8,10,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x6db35492e520e4c8314398834518828c2),(527,p 0x6db2d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step34922 : Forces 14 118 11 [1,4,0,8,0,10,3,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(667,p 0x6db35492a520e25062239482c518828c2),(333,p 0x6db2d492a4a0e25061e394824418820c2),(333,p 0x6d72949264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step34923 : Forces 14 118 11 [1,4,0,8,0,0,3,10,6,0,0,7,2] [] Required := by
  refine priced 9999 [(98,p 0x6db354916a40a51c9a641482c518828c2),(686,p 0x6db354916a40a51c9a239482c518828c2),(392,p 0x1b5ca52499e294824418820c2),(197,p 0x6ca52879629481c318818c2)] ?_
  decide +kernel

theorem step34924 : Forces 14 118 11 [1,4,0,8,0,0,3,0,6,10,0,7,2] [] Required := by
  refine priced 10002 [(106,p 0x6cd5a86ad25ca41caa2394834518828c2),(532,p 0x6cd5a86ad25ca41c9a2394834518828c2),(107,p 0x6cd5a86ad254a41c9a239482c518828c2),(212,p 0x6cd5a86ad254a41c99e31482c418820c2),(107,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step66482 : Forces 14 118 12 [1,4,0,8,0,0,3,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66483 : Forces 14 118 12 [1,4,11,8,0,0,3,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step66484 : Forces 14 118 12 [1,4,0,8,11,0,3,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step113063 : Forces 14 118 13 [1,4,0,8,0,11,3,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113064 : Forces 14 118 13 [1,4,12,8,0,11,3,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113065 : Forces 14 118 13 [1,4,0,8,12,11,3,0,6,0,10,7,2] [] Required := by
  refine priced 33 [(3,p 0x6cd524a948389418420a2c518828c2),(1,p 0x2e52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step113066 : Forces 14 118 13 [1,4,0,8,0,11,3,12,6,0,10,7,2] [] Required := by
  refine priced 10004 [(213,p 0xd9aa48d5206a8e2d462649483c718838c2),(425,p 0x6cd524529029472239482c418820c2),(639,p 0x1729491e294824418820c2)] ?_
  decide +kernel

theorem step113067 : Forces 14 118 13 [1,4,0,8,0,11,3,0,6,12,10,7,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e250622394824418820c2),(555,p 0x2a4a0e21061e394824418820c2),(556,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step66485 : Forces 14 118 12 [1,4,0,8,0,11,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step113063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113064⟩, True.intro⟩, step113065⟩, True.intro⟩, True.intro⟩, step113066⟩, True.intro⟩, step113067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66486 : Forces 14 118 12 [1,4,0,8,0,0,3,11,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step66487 : Forces 14 118 12 [1,4,0,8,0,0,3,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34925 : Forces 14 118 11 [1,4,0,8,0,0,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step66482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66483⟩, True.intro⟩, step66484⟩, step66485⟩, True.intro⟩, step66486⟩, True.intro⟩, step66487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18544 : Forces 14 118 10 [1,4,0,8,0,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34920⟩, True.intro⟩, step34921⟩, step34922⟩, True.intro⟩, step34923⟩, True.intro⟩, step34924⟩, step34925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9402 : Forces 14 118 9 [1,4,0,8,0,0,3,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18544
  decide +kernel

theorem step9403 : Forces 14 118 9 [1,4,0,0,8,0,3,0,6,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f2c518828c2),(1,p 0xdae52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step34926 : Forces 14 118 11 [1,4,0,0,0,8,3,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step113068 : Forces 14 118 13 [1,4,10,0,0,8,3,0,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step113069 : Forces 14 118 13 [1,4,10,12,0,8,3,0,6,0,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa4972d071483131ca40e51872883942),(4,p 0x6d72949264a0e21061e2948),(6,p 0x2e5294)] ?_
  decide +kernel

theorem step150395 : Forces 14 118 14 [1,4,10,0,12,8,3,0,6,0,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step150396 : Forces 14 118 14 [1,4,10,13,12,8,3,0,6,0,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150397 : Forces 14 118 14 [1,4,10,0,12,8,3,13,6,0,0,7,2] [] Required := by
  refine priced 10001 [(376,p 0x6db354916a40a51c78a41852082902),(422,p 0x6db314914a40a51c78a41852082902),(94,p 0x1b6cb52468841842082102),(235,p 0x1b64a52458841842082102),(141,p 0x1b5ca5242108),(140,p 0x6ca5282108),(47,p 0x5ad6)] ?_
  decide +kernel

theorem step150398 : Forces 14 118 14 [1,4,10,0,12,8,3,0,6,13,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab495290714830941478c41852082902),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step150399 : Forces 14 118 14 [1,4,10,0,12,8,3,0,6,0,13,7,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step113070 : Forces 14 118 13 [1,4,10,0,12,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step150395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150397⟩, True.intro⟩, step150398⟩, step150399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113071 : Forces 14 118 13 [1,4,10,0,0,8,3,12,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step113072 : Forces 14 118 13 [1,4,10,0,0,8,3,0,6,12,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step113073 : Forces 14 118 13 [1,4,10,0,0,8,3,0,6,0,12,7,2] [] Required := by
  refine priced 10002 [(714,p 0x192d49264a0e21061e58841842082102),(715,p 0x172949264a0e21061e58841842082102),(1428,p 0xa94a49121071a2108),(1429,p 0x294a162108)] ?_
  decide +kernel

theorem step66488 : Forces 14 118 12 [1,4,10,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step113068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113069⟩, step113070⟩, True.intro⟩, True.intro⟩, step113071⟩, True.intro⟩, step113072⟩, step113073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34927 : Forces 14 118 11 [1,4,10,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step66488
  decide +kernel

theorem step34928 : Forces 14 118 11 [1,4,0,10,0,8,3,0,6,0,0,7,2] [] Required := by
  refine priced 10002 [(556,p 0x6db35492a520e25062239482c518828c2),(277,p 0x6db2d492a4a0e25061e394824418820c2),(278,p 0x6db2d49264a0e25061e394824418820c2),(278,p 0x6d72949264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step34929 : Forces 14 118 11 [1,4,0,0,10,8,3,0,6,0,0,7,2] [] Required := by
  refine priced 10002 [(804,p 0x6db35492a520e250612828f34518828c2),(89,p 0x6db35492a520e250610828f2c418820c2),(178,p 0x1b5ca52499083891c318818c2),(90,p 0x1b54a52499083891c318818c2),(178,p 0x1b54a52489083891c318818c2)] ?_
  decide +kernel

theorem step34930 : Forces 14 118 11 [1,4,0,0,0,8,3,10,6,0,0,7,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34931 : Forces 14 118 11 [1,4,0,0,0,8,3,0,6,10,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c520c4cf34518828c2),(741,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(370,p 0x529418c6),(741,p 0x18c6)] ?_
  decide +kernel

theorem step113074 : Forces 14 118 13 [1,4,0,0,0,8,3,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step113075 : Forces 14 118 13 [1,4,12,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113076 : Forces 14 118 13 [1,4,0,12,0,8,3,0,6,0,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step150400 : Forces 14 118 14 [1,4,0,0,12,8,3,0,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150401 : Forces 14 118 14 [1,4,13,0,12,8,3,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168138 : Forces 14 118 15 [1,4,0,13,12,8,3,0,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168139 : Forces 14 118 15 [1,4,14,13,12,8,3,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168140 : Forces 14 118 15 [1,4,0,13,12,8,3,14,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step168141 : Forces 14 118 15 [1,4,0,13,12,8,3,0,6,14,10,7,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step150402 : Forces 14 118 14 [1,4,0,13,12,8,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step168138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168140⟩, True.intro⟩, step168141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150403 : Forces 14 118 14 [1,4,0,0,12,8,3,13,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step150404 : Forces 14 118 14 [1,4,0,0,12,8,3,0,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step113077 : Forces 14 118 13 [1,4,0,0,12,8,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step150400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150401⟩, step150402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150403⟩, True.intro⟩, step150404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113078 : Forces 14 118 13 [1,4,0,0,0,8,3,12,6,0,10,7,2] [] Required := by
  refine priced 10000 [(174,p 0x1b354916a40a51c528c4cf2c418820c2),(956,p 0x64b52452903cd24418820c2),(696,p 0x2e52923cd24318818c2),(87,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step113079 : Forces 14 118 13 [1,4,0,0,0,8,3,0,6,12,10,7,2] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step66489 : Forces 14 118 12 [1,4,0,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step113074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113075⟩, step113076⟩, step113077⟩, True.intro⟩, True.intro⟩, step113078⟩, True.intro⟩, step113079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34932 : Forces 14 118 11 [1,4,0,0,0,8,3,0,6,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step66489
  decide +kernel

theorem step18545 : Forces 14 118 10 [1,4,0,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34927⟩, step34928⟩, step34929⟩, True.intro⟩, True.intro⟩, step34930⟩, True.intro⟩, step34931⟩, step34932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9404 : Forces 14 118 9 [1,4,0,0,0,8,3,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18545
  decide +kernel

theorem step9405 : Forces 14 118 9 [1,4,0,0,0,0,3,8,6,0,0,7,2] [] Required := by
  refine priced 80 [(5,p 0xdb66a922d4816a3954cf2c518828c2),(1,p 0xdb65a92294814a3934cf2c518828c2),(1,p 0x36a94a4913cb24418820c2),(5,p 0xd94a50f2cb24318818c2)] ?_
  decide +kernel

theorem step9406 : Forces 14 118 9 [1,4,0,0,0,0,3,0,6,8,0,7,2] [] Required := by
  refine priced 9998 [(345,p 0xd9ab50d5a4b94839544f34518828c2),(345,p 0xd9ab50d5a4a94839344f2c518828c2),(344,p 0xd9ab50d5a4a9483933cd2c418820c2),(345,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step34933 : Forces 14 118 11 [1,4,0,0,0,0,3,0,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step34934 : Forces 14 118 11 [1,4,10,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step66490 : Forces 14 118 12 [1,4,0,10,0,0,3,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step66491 : Forces 14 118 12 [1,4,11,10,0,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113080 : Forces 14 118 13 [1,4,0,10,11,0,3,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113081 : Forces 14 118 13 [1,4,12,10,11,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113082 : Forces 14 118 13 [1,4,0,10,11,12,3,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113083 : Forces 14 118 13 [1,4,0,10,11,0,3,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113084 : Forces 14 118 13 [1,4,0,10,11,0,3,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66492 : Forces 14 118 12 [1,4,0,10,11,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step113080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113081⟩, True.intro⟩, True.intro⟩, step113082⟩, True.intro⟩, step113083⟩, True.intro⟩, step113084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113085 : Forces 14 118 13 [1,4,0,10,0,11,3,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113086 : Forces 14 118 13 [1,4,12,10,0,11,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150405 : Forces 14 118 14 [1,4,0,10,12,11,3,0,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150406 : Forces 14 118 14 [1,4,13,10,12,11,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150407 : Forces 14 118 14 [1,4,0,10,12,11,3,13,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step150408 : Forces 14 118 14 [1,4,0,10,12,11,3,0,6,13,8,7,2] [] Required := by
  refine collision 3 7 8 13 36 ?_
  decide +kernel

theorem step113087 : Forces 14 118 13 [1,4,0,10,12,11,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step150405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150407⟩, True.intro⟩, step150408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113088 : Forces 14 118 13 [1,4,0,10,0,11,3,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113089 : Forces 14 118 13 [1,4,0,10,0,11,3,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step66493 : Forces 14 118 12 [1,4,0,10,0,11,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step113085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113086⟩, True.intro⟩, step113087⟩, True.intro⟩, True.intro⟩, step113088⟩, True.intro⟩, step113089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66494 : Forces 14 118 12 [1,4,0,10,0,0,3,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step66495 : Forces 14 118 12 [1,4,0,10,0,0,3,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34935 : Forces 14 118 11 [1,4,0,10,0,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step66490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66491⟩, True.intro⟩, step66492⟩, step66493⟩, True.intro⟩, step66494⟩, True.intro⟩, step66495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66496 : Forces 14 118 12 [1,4,0,0,10,0,3,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step66497 : Forces 14 118 12 [1,4,11,0,10,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113090 : Forces 14 118 13 [1,4,0,11,10,0,3,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step113091 : Forces 14 118 13 [1,4,12,11,10,0,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step113092 : Forces 14 118 13 [1,4,0,11,10,12,3,0,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113093 : Forces 14 118 13 [1,4,0,11,10,0,3,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113094 : Forces 14 118 13 [1,4,0,11,10,0,3,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step66498 : Forces 14 118 12 [1,4,0,11,10,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step113090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113091⟩, True.intro⟩, True.intro⟩, step113092⟩, True.intro⟩, step113093⟩, True.intro⟩, step113094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113095 : Forces 14 118 13 [1,4,0,0,10,11,3,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113096 : Forces 14 118 13 [1,4,12,0,10,11,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150409 : Forces 14 118 14 [1,4,0,12,10,11,3,0,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step150410 : Forces 14 118 14 [1,4,13,12,10,11,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150411 : Forces 14 118 14 [1,4,0,12,10,11,3,13,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step150412 : Forces 14 118 14 [1,4,0,12,10,11,3,0,6,13,8,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step113097 : Forces 14 118 13 [1,4,0,12,10,11,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step150409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150411⟩, True.intro⟩, step150412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113098 : Forces 14 118 13 [1,4,0,0,10,11,3,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113099 : Forces 14 118 13 [1,4,0,0,10,11,3,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step66499 : Forces 14 118 12 [1,4,0,0,10,11,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step113095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113096⟩, step113097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113098⟩, True.intro⟩, step113099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66500 : Forces 14 118 12 [1,4,0,0,10,0,3,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step66501 : Forces 14 118 12 [1,4,0,0,10,0,3,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34936 : Forces 14 118 11 [1,4,0,0,10,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step66496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66497⟩, step66498⟩, True.intro⟩, step66499⟩, True.intro⟩, step66500⟩, True.intro⟩, step66501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66502 : Forces 14 118 12 [1,4,0,0,0,10,3,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step66503 : Forces 14 118 12 [1,4,11,0,0,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113100 : Forces 14 118 13 [1,4,0,11,0,10,3,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113101 : Forces 14 118 13 [1,4,12,11,0,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168142 : Forces 14 118 15 [1,4,0,11,12,10,3,0,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168143 : Forces 14 118 15 [1,4,14,11,12,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step168144 : Forces 14 118 15 [1,4,0,11,12,10,3,14,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step168145 : Forces 14 118 15 [1,4,0,11,12,10,3,0,6,14,8,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step150413 : Forces 14 118 14 [1,4,0,11,12,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step168142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168144⟩, True.intro⟩, step168145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113102 : Forces 14 118 13 [1,4,0,11,12,10,3,0,6,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step150413
  decide +kernel

theorem step113103 : Forces 14 118 13 [1,4,0,11,0,10,3,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113104 : Forces 14 118 13 [1,4,0,11,0,10,3,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step66504 : Forces 14 118 12 [1,4,0,11,0,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step113100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113101⟩, True.intro⟩, step113102⟩, True.intro⟩, True.intro⟩, step113103⟩, True.intro⟩, step113104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113105 : Forces 14 118 13 [1,4,0,0,11,10,3,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step113106 : Forces 14 118 13 [1,4,12,0,11,10,3,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168146 : Forces 14 118 15 [1,4,0,12,11,10,3,0,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step168147 : Forces 14 118 15 [1,4,14,12,11,10,3,0,6,0,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x365a924c941c4a0c)] ?_
  decide +kernel

theorem step168148 : Forces 14 118 15 [1,4,0,12,11,10,3,14,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step168149 : Forces 14 118 15 [1,4,0,12,11,10,3,0,6,14,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step150414 : Forces 14 118 14 [1,4,0,12,11,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step168146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168148⟩, True.intro⟩, step168149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113107 : Forces 14 118 13 [1,4,0,12,11,10,3,0,6,0,8,7,2] [] Required := by
  refine advance 5 7 ?_ step150414
  decide +kernel

theorem step113108 : Forces 14 118 13 [1,4,0,0,11,10,3,12,6,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step113109 : Forces 14 118 13 [1,4,0,0,11,10,3,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step66505 : Forces 14 118 12 [1,4,0,0,11,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step113105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113106⟩, step113107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113108⟩, True.intro⟩, step113109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66506 : Forces 14 118 12 [1,4,0,0,0,10,3,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step66507 : Forces 14 118 12 [1,4,0,0,0,10,3,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34937 : Forces 14 118 11 [1,4,0,0,0,10,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step66502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66503⟩, step66504⟩, step66505⟩, True.intro⟩, True.intro⟩, step66506⟩, True.intro⟩, step66507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34938 : Forces 14 118 11 [1,4,0,0,0,0,3,10,6,0,8,7,2] [] Required := by
  refine priced 10002 [(323,p 0x366a9235481aa3954d334518828c2),(161,p 0x366a9235481aa3954d12c518828c2),(1774,p 0x14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step34939 : Forces 14 118 11 [1,4,0,0,0,0,3,0,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step18546 : Forces 14 118 10 [1,4,0,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step34933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34934⟩, step34935⟩, step34936⟩, step34937⟩, True.intro⟩, step34938⟩, True.intro⟩, step34939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9407 : Forces 14 118 9 [1,4,0,0,0,0,3,0,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step18546
  decide +kernel

theorem step3944 : Forces 14 118 8 [1,4,0,0,0,0,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step9400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9401⟩, step9402⟩, step9403⟩, step9404⟩, True.intro⟩, step9405⟩, True.intro⟩, step9406⟩, step9407⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
