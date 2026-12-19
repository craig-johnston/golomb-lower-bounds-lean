import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4791 : Forces 13 101 7 [1,0,0,2,0,0,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step4792 : Forces 13 101 7 [1,6,0,2,0,0,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4793 : Forces 13 101 7 [1,0,6,2,0,0,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(613,p 0x65931282a9a2394818a3162882),(142,p 0x65931282699e314818a3122082),(283,p 0x65525282289a314814a3122082),(141,p 0x32a92941144b14a4122082),(283,p 0x32992941144b14a4122082),(47,p 0x294a1e318c)] ?_
  decide +kernel

theorem step4794 : Forces 13 101 7 [1,0,0,2,6,0,0,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step25524 : Forces 13 101 9 [1,0,0,2,0,6,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step108444 : Forces 13 101 11 [1,8,0,2,0,6,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108445 : Forces 13 101 11 [1,8,10,2,0,6,0,5,0,0,4,3] [] Required := by
  refine priced 10004 [(313,p 0x6592d282641cc3462902946),(937,p 0x65525282641cc3462902946),(938,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step108446 : Forces 13 101 11 [1,8,0,2,10,6,0,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step175038 : Forces 13 101 12 [1,8,0,2,0,6,10,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step175039 : Forces 13 101 12 [1,8,11,2,0,6,10,5,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step175040 : Forces 13 101 12 [1,8,0,2,11,6,10,5,0,0,4,3] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step175041 : Forces 13 101 12 [1,8,0,2,0,6,10,5,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step175042 : Forces 13 101 12 [1,8,0,2,0,6,10,5,0,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step108447 : Forces 13 101 11 [1,8,0,2,0,6,10,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step175038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175039⟩, True.intro⟩, step175040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175041⟩, step175042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175043 : Forces 13 101 12 [1,8,0,2,0,6,0,5,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175044 : Forces 13 101 12 [1,8,11,2,0,6,0,5,10,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0xc98a48c520992731120a40c51862883142),(322,p 0x32629229482649cc3462902946),(968,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step175045 : Forces 13 101 12 [1,8,0,2,11,6,0,5,10,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730839441c834518828c2),(527,p 0xc98a48c520992730739439c82c518828c2)] ?_
  decide +kernel

theorem step263138 : Forces 13 101 13 [1,8,0,2,0,6,11,5,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263139 : Forces 13 101 13 [1,8,12,2,0,6,11,5,10,0,4,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step263140 : Forces 13 101 13 [1,8,0,2,12,6,11,5,10,0,4,3] [] Required := by
  refine priced 84 [(3,p 0x19314918a40c51c528c34518828c2),(3,p 0xc98a48c5205a8e34518828c2),(4,p 0x629424418820c2)] ?_
  decide +kernel

theorem step263141 : Forces 13 101 13 [1,8,0,2,0,6,11,5,10,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step175046 : Forces 13 101 12 [1,8,0,2,0,6,11,5,10,0,4,3] [] Required := by
  refine splitGap ?_ step263138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263139⟩, True.intro⟩, step263140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175047 : Forces 13 101 12 [1,8,0,2,0,6,0,5,10,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step108448 : Forces 13 101 11 [1,8,0,2,0,6,0,5,10,0,4,3] [] Required := by
  refine splitGap ?_ step175043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175044⟩, True.intro⟩, step175045⟩, True.intro⟩, step175046⟩, True.intro⟩, True.intro⟩, step175047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175048 : Forces 13 101 12 [1,8,0,2,0,6,0,5,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175049 : Forces 13 101 12 [1,8,11,2,0,6,0,5,0,10,4,3] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step175050 : Forces 13 101 12 [1,8,0,2,11,6,0,5,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step175051 : Forces 13 101 12 [1,8,0,2,0,6,11,5,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step175052 : Forces 13 101 12 [1,8,0,2,0,6,0,5,11,10,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108449 : Forces 13 101 11 [1,8,0,2,0,6,0,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step175048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175049⟩, True.intro⟩, step175050⟩, True.intro⟩, step175051⟩, True.intro⟩, step175052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56428 : Forces 13 101 10 [1,8,0,2,0,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step108444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108445⟩, True.intro⟩, step108446⟩, True.intro⟩, step108447⟩, True.intro⟩, step108448⟩, step108449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25525 : Forces 13 101 9 [1,8,0,2,0,6,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step56428
  decide +kernel

theorem step25526 : Forces 13 101 9 [1,0,8,2,0,6,0,5,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x32c98941524e622414818a3162882),(1,p 0x32b94941320e61a314814a3122082),(1,p 0x195494a0890730d14a4122082)] ?_
  decide +kernel

theorem step25527 : Forces 13 101 9 [1,0,0,2,8,6,0,5,0,0,4,3] [] Required := by
  refine priced 61 [(1,p 0x32c98941524e610728839069a3082),(3,p 0x32c98941524e61072883906962882),(1,p 0x32c98941324e61072883906962882),(1,p 0x32c96941120e61072873905962882)] ?_
  decide +kernel

theorem step56429 : Forces 13 101 10 [1,0,0,2,0,6,8,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step175053 : Forces 13 101 12 [1,9,0,2,0,6,8,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step175054 : Forces 13 101 12 [1,9,11,2,0,6,8,5,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step175055 : Forces 13 101 12 [1,9,0,2,11,6,8,5,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175056 : Forces 13 101 12 [1,9,0,2,0,6,8,5,11,0,4,3] [] Required := by
  refine priced 9996 [(317,p 0xc98a48c520628e294622414834518828c2),(397,p 0x64c5246290294722414834518828c2),(476,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step263142 : Forces 13 101 13 [1,9,0,2,0,6,8,5,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step263143 : Forces 13 101 13 [1,9,12,2,0,6,8,5,0,11,4,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step263144 : Forces 13 101 13 [1,9,0,2,12,6,8,5,0,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step263145 : Forces 13 101 13 [1,9,0,2,0,6,8,5,12,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step175057 : Forces 13 101 12 [1,9,0,2,0,6,8,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step263142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263143⟩, True.intro⟩, step263144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108450 : Forces 13 101 11 [1,9,0,2,0,6,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step175053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175054⟩, True.intro⟩, step175055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175056⟩, step175057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56430 : Forces 13 101 10 [1,9,0,2,0,6,8,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step108450
  decide +kernel

theorem step56431 : Forces 13 101 10 [1,0,9,2,0,6,8,5,0,0,4,3] [] Required := by
  refine priced 10000 [(133,p 0x1964c4a0624e312626494820a31a3082),(267,p 0x1964c4a0624e312622414820a31a3082),(333,p 0x655252812938d18a4122082),(334,p 0x32a92940d18a4122082),(333,p 0x32a92940b14a4122082)] ?_
  decide +kernel

theorem step56432 : Forces 13 101 10 [1,0,0,2,9,6,8,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step56433 : Forces 13 101 10 [1,0,0,2,0,6,8,5,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step56434 : Forces 13 101 10 [1,0,0,2,0,6,8,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step25528 : Forces 13 101 9 [1,0,0,2,0,6,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step56429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56430⟩, step56431⟩, True.intro⟩, step56432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56433⟩, step56434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25529 : Forces 13 101 9 [1,0,0,2,0,6,0,5,8,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step56435 : Forces 13 101 10 [1,0,0,2,0,6,0,5,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step175058 : Forces 13 101 12 [1,9,0,2,0,6,0,5,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175059 : Forces 13 101 12 [1,9,11,2,0,6,0,5,0,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step175060 : Forces 13 101 12 [1,9,0,2,11,6,0,5,0,8,4,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step353505 : Forces 13 101 14 [1,9,0,2,0,6,11,5,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353506 : Forces 13 101 14 [1,9,13,2,0,6,11,5,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353507 : Forces 13 101 14 [1,9,0,2,13,6,11,5,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353508 : Forces 13 101 14 [1,9,0,2,0,6,11,5,13,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step263146 : Forces 13 101 13 [1,9,0,2,0,6,11,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step353505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353506⟩, True.intro⟩, step353507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175061 : Forces 13 101 12 [1,9,0,2,0,6,11,5,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263146
  decide +kernel

theorem step175062 : Forces 13 101 12 [1,9,0,2,0,6,0,5,11,8,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108451 : Forces 13 101 11 [1,9,0,2,0,6,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step175058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175059⟩, True.intro⟩, step175060⟩, True.intro⟩, step175061⟩, True.intro⟩, step175062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56436 : Forces 13 101 10 [1,9,0,2,0,6,0,5,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step108451
  decide +kernel

theorem step56437 : Forces 13 101 10 [1,0,9,2,0,6,0,5,0,8,4,3] [] Required := by
  refine priced 10003 [(333,p 0xc98941524e61e394818a3122082),(334,p 0xc98941324e61e314818a3122082),(1000,p 0xa92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step56438 : Forces 13 101 10 [1,0,0,2,9,6,0,5,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step56439 : Forces 13 101 10 [1,0,0,2,0,6,9,5,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step56440 : Forces 13 101 10 [1,0,0,2,0,6,0,5,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25530 : Forces 13 101 9 [1,0,0,2,0,6,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step56435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56436⟩, step56437⟩, True.intro⟩, step56438⟩, True.intro⟩, step56439⟩, True.intro⟩, step56440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11563 : Forces 13 101 8 [1,0,0,2,0,6,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step25524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25525⟩, step25526⟩, True.intro⟩, step25527⟩, True.intro⟩, step25528⟩, True.intro⟩, step25529⟩, step25530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4795 : Forces 13 101 7 [1,0,0,2,0,6,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11563
  decide +kernel

theorem step25531 : Forces 13 101 9 [1,0,0,2,0,0,6,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step108452 : Forces 13 101 11 [1,8,0,2,0,0,6,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108453 : Forces 13 101 11 [1,8,10,2,0,0,6,5,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a079a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step108454 : Forces 13 101 11 [1,8,0,2,10,0,6,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step263147 : Forces 13 101 13 [1,8,0,2,0,10,6,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263148 : Forces 13 101 13 [1,8,12,2,0,10,6,5,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step263149 : Forces 13 101 13 [1,8,0,2,12,10,6,5,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step263150 : Forces 13 101 13 [1,8,0,2,0,10,6,5,12,0,4,3] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520628e294622414834518828c2),(3,p 0x64c52462902d4722414834518828c2),(4,p 0x314a1a294824418820c2)] ?_
  decide +kernel

theorem step263151 : Forces 13 101 13 [1,8,0,2,0,10,6,5,0,12,4,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step175063 : Forces 13 101 12 [1,8,0,2,0,10,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step263147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263148⟩, True.intro⟩, step263149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263150⟩, step263151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108455 : Forces 13 101 11 [1,8,0,2,0,10,6,5,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step175063
  decide +kernel

theorem step108456 : Forces 13 101 11 [1,8,0,2,0,0,6,5,10,0,4,3] [] Required := by
  refine priced 101 [(7,p 0x19314918a40b51c9a2414834518828c2),(1,p 0xc98a48b52099a31482c418820c2),(4,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step263152 : Forces 13 101 13 [1,8,0,2,0,0,6,5,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step263153 : Forces 13 101 13 [1,8,12,2,0,0,6,5,0,10,4,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step263154 : Forces 13 101 13 [1,8,0,2,12,0,6,5,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step353509 : Forces 13 101 14 [1,8,0,2,0,12,6,5,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353510 : Forces 13 101 14 [1,8,13,2,0,12,6,5,0,10,4,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step353511 : Forces 13 101 14 [1,8,0,2,13,12,6,5,0,10,4,3] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c34518828c2),(455,p 0x20c6)] ?_
  decide +kernel

theorem step353512 : Forces 13 101 14 [1,8,0,2,0,12,6,5,13,10,4,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step263155 : Forces 13 101 13 [1,8,0,2,0,12,6,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step353509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353510⟩, True.intro⟩, step353511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263156 : Forces 13 101 13 [1,8,0,2,0,0,6,5,12,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step175064 : Forces 13 101 12 [1,8,0,2,0,0,6,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step263152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263153⟩, True.intro⟩, step263154⟩, step263155⟩, True.intro⟩, True.intro⟩, step263156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108457 : Forces 13 101 11 [1,8,0,2,0,0,6,5,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step175064
  decide +kernel

theorem step56441 : Forces 13 101 10 [1,8,0,2,0,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step108452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108453⟩, True.intro⟩, step108454⟩, step108455⟩, True.intro⟩, True.intro⟩, step108456⟩, step108457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25532 : Forces 13 101 9 [1,8,0,2,0,0,6,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step56441
  decide +kernel

theorem step25533 : Forces 13 101 9 [1,0,8,2,0,0,6,5,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x32c98940c49caa2414820a3162882),(782,p 0x32b92940949c89e294814a3122082),(156,p 0x32b92940949c89a294814a3122082),(156,p 0x195494a089a294814a3122082),(157,p 0x195494a0896294814a3122082)] ?_
  decide +kernel

theorem step25534 : Forces 13 101 9 [1,0,0,2,8,0,6,5,0,0,4,3] [] Required := by
  refine priced 50 [(3,p 0x32c98940c49c89062883106962882),(2,p 0x32c94940949c89062883106962882)] ?_
  decide +kernel

theorem step56442 : Forces 13 101 10 [1,0,0,2,0,8,6,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step263157 : Forces 13 101 13 [1,9,0,2,0,8,6,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263158 : Forces 13 101 13 [1,9,12,2,0,8,6,5,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step263159 : Forces 13 101 13 [1,9,0,2,12,8,6,5,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step263160 : Forces 13 101 13 [1,9,0,2,0,8,6,5,12,0,4,3] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520628e294622414834518828c2),(3,p 0x64c52462902d4722414834518828c2),(4,p 0x314a1a294824418820c2)] ?_
  decide +kernel

theorem step263161 : Forces 13 101 13 [1,9,0,2,0,8,6,5,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step175065 : Forces 13 101 12 [1,9,0,2,0,8,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step263157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263158⟩, True.intro⟩, step263159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263160⟩, step263161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108458 : Forces 13 101 11 [1,9,0,2,0,8,6,5,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step175065
  decide +kernel

theorem step56443 : Forces 13 101 10 [1,9,0,2,0,8,6,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step108458
  decide +kernel

theorem step56444 : Forces 13 101 10 [1,0,9,2,0,8,6,5,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step56445 : Forces 13 101 10 [1,0,0,2,9,8,6,5,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step56446 : Forces 13 101 10 [1,0,0,2,0,8,6,5,9,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step56447 : Forces 13 101 10 [1,0,0,2,0,8,6,5,0,9,4,3] [] Required := by
  refine priced 9998 [(833,p 0xc98940a49c4a4c4482906922082),(834,p 0x4a522c529048a1082),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step25535 : Forces 13 101 9 [1,0,0,2,0,8,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step56442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56443⟩, step56444⟩, True.intro⟩, step56445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56446⟩, step56447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25536 : Forces 13 101 9 [1,0,0,2,0,0,6,5,8,0,4,3] [] Required := by
  refine priced 10002 [(667,p 0x326292314816a3934482906962882),(222,p 0x326292314814a3933c72905922082),(222,p 0x16a5112c52904922082),(222,p 0x631848a1082)] ?_
  decide +kernel

theorem step25537 : Forces 13 101 9 [1,0,0,2,0,0,6,5,0,8,4,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482906962882),(715,p 0x12948f2c529048a1082),(714,p 0x631848a1082)] ?_
  decide +kernel

theorem step11564 : Forces 13 101 8 [1,0,0,2,0,0,6,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step25531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25532⟩, step25533⟩, True.intro⟩, step25534⟩, step25535⟩, True.intro⟩, True.intro⟩, step25536⟩, step25537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4796 : Forces 13 101 7 [1,0,0,2,0,0,6,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11564
  decide +kernel

theorem step4797 : Forces 13 101 7 [1,0,0,2,0,0,0,5,6,0,4,3] [] Required := by
  refine priced 10000 [(806,p 0x64c52462904d34472905962882),(162,p 0x64c52462904d33c72905922082),(161,p 0x64c5245a904d33462905922082),(242,p 0x44631848a1082),(242,p 0x18c60a1082)] ?_
  decide +kernel

theorem step25538 : Forces 13 101 9 [1,0,0,2,0,0,0,5,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step175066 : Forces 13 101 12 [1,8,0,2,0,0,0,5,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step175067 : Forces 13 101 12 [1,8,11,2,0,0,0,5,0,6,4,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step175068 : Forces 13 101 12 [1,8,0,2,11,0,0,5,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step263162 : Forces 13 101 13 [1,8,0,2,0,11,0,5,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step263163 : Forces 13 101 13 [1,8,12,2,0,11,0,5,0,6,4,3] [] Required := by
  refine priced 9999 [(588,p 0x1931282641cc3462902946),(2353,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step263164 : Forces 13 101 13 [1,8,0,2,12,11,0,5,0,6,4,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0990730839439c834518828c2),(370,p 0x3262504c839839ca2c418820c2),(1852,p 0x39ce)] ?_
  decide +kernel

theorem step406111 : Forces 13 101 15 [1,8,0,2,0,11,12,5,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406112 : Forces 13 101 15 [1,8,14,2,0,11,12,5,0,6,4,3] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step433064 : Forces 13 101 16 [1,8,0,2,14,11,12,5,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433065 : Forces 13 101 16 [1,8,15,2,14,11,12,5,0,6,4,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step433066 : Forces 13 101 16 [1,8,0,2,14,11,12,5,15,6,4,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step406113 : Forces 13 101 15 [1,8,0,2,14,11,12,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step433064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406114 : Forces 13 101 15 [1,8,0,2,0,11,12,5,14,6,4,3] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step353513 : Forces 13 101 14 [1,8,0,2,0,11,12,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step406111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406112⟩, True.intro⟩, step406113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263165 : Forces 13 101 13 [1,8,0,2,0,11,12,5,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step353513
  decide +kernel

theorem step263166 : Forces 13 101 13 [1,8,0,2,0,11,0,5,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175069 : Forces 13 101 12 [1,8,0,2,0,11,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step263162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263163⟩, True.intro⟩, step263164⟩, True.intro⟩, step263165⟩, True.intro⟩, step263166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175070 : Forces 13 101 12 [1,8,0,2,0,0,11,5,0,6,4,3] [] Required := by
  refine priced 9999 [(769,p 0xc98940949c89a31482c418820c2),(1539,p 0x12948d2c529020c6),(1538,p 0x12948d2c529018c6)] ?_
  decide +kernel

theorem step175071 : Forces 13 101 12 [1,8,0,2,0,0,0,5,11,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step108459 : Forces 13 101 11 [1,8,0,2,0,0,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step175066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175067⟩, True.intro⟩, step175068⟩, step175069⟩, step175070⟩, True.intro⟩, step175071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56448 : Forces 13 101 10 [1,8,0,2,0,0,0,5,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step108459
  decide +kernel

theorem step25539 : Forces 13 101 9 [1,8,0,2,0,0,0,5,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step56448
  decide +kernel

theorem step25540 : Forces 13 101 9 [1,0,8,2,0,0,0,5,0,6,4,3] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step25541 : Forces 13 101 9 [1,0,0,2,8,0,0,5,0,6,4,3] [] Required := by
  refine collision 3 5 9 11 10 ?_
  decide +kernel

theorem step56449 : Forces 13 101 10 [1,0,0,2,0,8,0,5,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step56450 : Forces 13 101 10 [1,9,0,2,0,8,0,5,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step56451 : Forces 13 101 10 [1,0,9,2,0,8,0,5,0,6,4,3] [] Required := by
  refine priced 10003 [(333,p 0xc98941524e61e394818a3122082),(334,p 0xc98941324e61e314818a3122082),(1000,p 0xa92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step56452 : Forces 13 101 10 [1,0,0,2,9,8,0,5,0,6,4,3] [] Required := by
  refine priced 10001 [(141,p 0xc98941524e610728839079a3082),(422,p 0xc98941524e61072883906962882),(141,p 0xc98941324e61072883906962882),(141,p 0xc98941324e61072873905962882),(141,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step56453 : Forces 13 101 10 [1,0,0,2,0,8,9,5,0,6,4,3] [] Required := by
  refine priced 9998 [(833,p 0xc98940a49c4a4c4482906922082),(834,p 0x4a522c529048a1082),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step56454 : Forces 13 101 10 [1,0,0,2,0,8,0,5,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25542 : Forces 13 101 9 [1,0,0,2,0,8,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step56449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56450⟩, step56451⟩, True.intro⟩, step56452⟩, True.intro⟩, step56453⟩, True.intro⟩, step56454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25543 : Forces 13 101 9 [1,0,0,2,0,0,8,5,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step25544 : Forces 13 101 9 [1,0,0,2,0,0,0,5,8,6,4,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step11565 : Forces 13 101 8 [1,0,0,2,0,0,0,5,0,6,4,3] [] Required := by
  refine splitGap ?_ step25538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25539⟩, step25540⟩, True.intro⟩, step25541⟩, step25542⟩, step25543⟩, True.intro⟩, step25544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4798 : Forces 13 101 7 [1,0,0,2,0,0,0,5,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step11565
  decide +kernel

theorem step1718 : Forces 13 101 6 [1,0,0,2,0,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step4791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4792⟩, step4793⟩, True.intro⟩, step4794⟩, step4795⟩, step4796⟩, True.intro⟩, step4797⟩, step4798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4799 : Forces 13 101 7 [1,0,0,2,0,0,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

theorem step4800 : Forces 13 101 7 [1,6,0,2,0,0,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4801 : Forces 13 101 7 [1,0,6,2,0,0,0,0,5,0,4,3] [] Required := by
  refine priced 9999 [(333,p 0x64c524ca699e394818a3162882),(334,p 0x64c524ca699a314818a3162882),(333,p 0x64c524aa699a314818a3162882),(333,p 0x64b5249a689a294814a3122082),(1000,p 0x1e318c)] ?_
  decide +kernel

theorem step4802 : Forces 13 101 7 [1,0,0,2,6,0,0,0,5,0,4,3] [] Required := by
  refine priced 9998 [(98,p 0x64c524cae99062873106962882),(22,p 0x64c524cae99062873105962882),(655,p 0x64c524ca699062873105962882),(120,p 0x64c524ca688e62873105962882),(11,p 0x64c524ba688e62873105962882),(87,p 0x64c524ba678e62873105962882),(33,p 0x64c5249a678e62873105922082),(98,p 0x64c5249a278e62873105922082),(22,p 0x64c52489e78c628631048a1082),(612,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step4803 : Forces 13 101 7 [1,0,0,2,0,6,0,0,5,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step4804 : Forces 13 101 7 [1,0,0,2,0,0,6,0,5,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x64c524b9483933c72905962882),(1,p 0x64c524a9283933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step4805 : Forces 13 101 7 [1,0,0,2,0,0,0,6,5,0,4,3] [] Required := by
  refine priced 10000 [(806,p 0x64c52462904d34472905962882),(162,p 0x64c52462904d33c72905922082),(161,p 0x64c5245a904d33462905922082),(242,p 0x44631848a1082),(242,p 0x18c60a1082)] ?_
  decide +kernel

theorem step4806 : Forces 13 101 7 [1,0,0,2,0,0,0,0,5,6,4,3] [] Required := by
  refine priced 9 [(1,p 0x1954f3c72905922082),(1,p 0x113cf2c529048a1082)] ?_
  decide +kernel

theorem step1719 : Forces 13 101 6 [1,0,0,2,0,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step4799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4800⟩, step4801⟩, True.intro⟩, step4802⟩, step4803⟩, step4804⟩, step4805⟩, True.intro⟩, step4806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4807 : Forces 13 101 7 [1,0,0,2,0,0,0,0,0,5,4,3] [6] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step4808 : Forces 13 101 7 [1,6,0,2,0,0,0,0,0,5,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4809 : Forces 13 101 7 [1,0,6,2,0,0,0,0,0,5,4,3] [] Required := by
  refine priced 6 [(1,p 0x32aa289a314818a3122082)] ?_
  decide +kernel

theorem step4810 : Forces 13 101 7 [1,0,0,2,6,0,0,0,0,5,4,3] [] Required := by
  refine priced 10002 [(458,p 0x32cb289062883106962882),(584,p 0x32aa288e62873105962882),(166,p 0x2a89e78c628631038a1082),(667,p 0x12948f18c60a1082)] ?_
  decide +kernel

theorem step4811 : Forces 13 101 7 [1,0,0,2,0,6,0,0,0,5,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x32ba241cc3c72905922082),(714,p 0x111ce70a1082),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step4812 : Forces 13 101 7 [1,0,0,2,0,0,6,0,0,5,4,3] [] Required := by
  refine priced 10000 [(556,p 0x32b9483913c72905922082),(555,p 0x32a9283913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step25545 : Forces 13 101 9 [1,0,0,2,0,0,0,6,0,5,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step25546 : Forces 13 101 9 [1,8,0,2,0,0,0,6,0,5,4,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step25547 : Forces 13 101 9 [1,0,8,2,0,0,0,6,0,5,4,3] [] Required := by
  refine priced 9998 [(222,p 0x1931282a8a241481ca3162882),(1111,p 0x192d282289a314814a3122082),(778,p 0x113cb14a40a1082)] ?_
  decide +kernel

theorem step25548 : Forces 13 101 9 [1,0,0,2,8,0,0,6,0,5,4,3] [] Required := by
  refine priced 9997 [(345,p 0x1931282699062883106962882),(345,p 0x1931282699062873105962882),(344,p 0x1931282689062873105962882),(345,p 0x44631838a1082)] ?_
  decide +kernel

theorem step108460 : Forces 13 101 11 [1,0,0,2,0,8,0,6,0,5,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step108461 : Forces 13 101 11 [1,10,0,2,0,8,0,6,0,5,4,3] [] Required := by
  refine priced 10003 [(1429,p 0xc96941120e61a31482c418820c2),(2857,p 0x739c294a),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step108462 : Forces 13 101 11 [1,0,10,2,0,8,0,6,0,5,4,3] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step108463 : Forces 13 101 11 [1,0,0,2,10,8,0,6,0,5,4,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step108464 : Forces 13 101 11 [1,0,0,2,0,8,10,6,0,5,4,3] [] Required := by
  refine priced 9998 [(833,p 0xc98940b49c4a4c4482906962882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step108465 : Forces 13 101 11 [1,0,0,2,0,8,0,6,10,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step56455 : Forces 13 101 10 [1,0,0,2,0,8,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step108460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step108461⟩, step108462⟩, True.intro⟩, step108463⟩, True.intro⟩, step108464⟩, True.intro⟩, step108465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25549 : Forces 13 101 9 [1,0,0,2,0,8,0,6,0,5,4,3] [] Required := by
  refine advance 9 11 ?_ step56455
  decide +kernel

theorem step25550 : Forces 13 101 9 [1,0,0,2,0,0,8,6,0,5,4,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482906962882),(715,p 0x12948f2c529048a1082),(714,p 0x631848a1082)] ?_
  decide +kernel

theorem step25551 : Forces 13 101 9 [1,0,0,2,0,0,0,6,8,5,4,3] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step11566 : Forces 13 101 8 [1,0,0,2,0,0,0,6,0,5,4,3] [] Required := by
  refine splitGap ?_ step25545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25546⟩, step25547⟩, True.intro⟩, step25548⟩, step25549⟩, step25550⟩, True.intro⟩, step25551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4813 : Forces 13 101 7 [1,0,0,2,0,0,0,6,0,5,4,3] [] Required := by
  refine advance 10 12 ?_ step11566
  decide +kernel

theorem step4814 : Forces 13 101 7 [1,0,0,2,0,0,0,0,6,5,4,3] [] Required := by
  refine priced 9 [(1,p 0x1954f3c72905922082),(1,p 0x113cf2c529048a1082)] ?_
  decide +kernel

theorem step1720 : Forces 13 101 6 [1,0,0,2,0,0,0,0,0,5,4,3] [] Required := by
  refine splitGap ?_ step4807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4808⟩, step4809⟩, True.intro⟩, step4810⟩, step4811⟩, step4812⟩, step4813⟩, step4814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103 : Forces 13 101 4 [1,0,0,0,2,0,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594d320c51e5962882),(1,p 0x196596534d11cc51a4922082),(1,p 0x196594d344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
