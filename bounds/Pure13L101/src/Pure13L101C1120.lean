import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35398 : Forces 13 101 9 [1,0,0,3,0,7,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step135254 : Forces 13 101 11 [1,8,0,3,0,7,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135255 : Forces 13 101 11 [1,8,10,3,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730f1ca40c51852882942),(666,p 0x64c5249a641cc3462902946),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step211842 : Forces 13 101 12 [1,8,0,3,10,7,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211843 : Forces 13 101 12 [1,8,11,3,10,7,0,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step304423 : Forces 13 101 13 [1,8,0,3,10,7,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304424 : Forces 13 101 13 [1,8,12,3,10,7,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 3 6 20 ?_
  decide +kernel

theorem step304425 : Forces 13 101 13 [1,8,0,3,10,7,11,12,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step304426 : Forces 13 101 13 [1,8,0,3,10,7,11,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211844 : Forces 13 101 12 [1,8,0,3,10,7,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304425⟩, True.intro⟩, step304426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211845 : Forces 13 101 12 [1,8,0,3,10,7,0,11,5,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730839441c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step211846 : Forces 13 101 12 [1,8,0,3,10,7,0,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step135256 : Forces 13 101 11 [1,8,0,3,10,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211844⟩, step211845⟩, True.intro⟩, step211846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211847 : Forces 13 101 12 [1,8,0,3,0,7,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step304427 : Forces 13 101 13 [1,8,11,3,0,7,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step304428 : Forces 13 101 13 [1,8,11,3,12,7,10,0,5,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step304429 : Forces 13 101 13 [1,8,11,3,0,7,10,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step304430 : Forces 13 101 13 [1,8,11,3,0,7,10,0,5,12,4,2] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step211848 : Forces 13 101 12 [1,8,11,3,0,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304428⟩, True.intro⟩, True.intro⟩, step304429⟩, True.intro⟩, step304430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304431 : Forces 13 101 13 [1,8,0,3,11,7,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304432 : Forces 13 101 13 [1,8,12,3,11,7,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step304433 : Forces 13 101 13 [1,8,0,3,11,7,10,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step304434 : Forces 13 101 13 [1,8,0,3,11,7,10,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step211849 : Forces 13 101 12 [1,8,0,3,11,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304433⟩, True.intro⟩, step304434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304435 : Forces 13 101 13 [1,8,0,3,0,7,10,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304436 : Forces 13 101 13 [1,8,12,3,0,7,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step304437 : Forces 13 101 13 [1,8,0,3,12,7,10,11,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step304438 : Forces 13 101 13 [1,8,0,3,0,7,10,11,5,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step211850 : Forces 13 101 12 [1,8,0,3,0,7,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304436⟩, True.intro⟩, step304437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211851 : Forces 13 101 12 [1,8,0,3,0,7,10,0,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135257 : Forces 13 101 11 [1,8,0,3,0,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211848⟩, True.intro⟩, step211849⟩, True.intro⟩, True.intro⟩, step211850⟩, True.intro⟩, step211851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211852 : Forces 13 101 12 [1,8,0,3,0,7,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step304439 : Forces 13 101 13 [1,8,11,3,0,7,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step304440 : Forces 13 101 13 [1,8,11,3,12,7,0,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304441 : Forces 13 101 13 [1,8,11,3,0,7,12,10,5,0,4,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step304442 : Forces 13 101 13 [1,8,11,3,0,7,0,10,5,12,4,2] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step211853 : Forces 13 101 12 [1,8,11,3,0,7,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304440⟩, True.intro⟩, step304441⟩, True.intro⟩, True.intro⟩, step304442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211854 : Forces 13 101 12 [1,8,0,3,11,7,0,10,5,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730839441c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step304443 : Forces 13 101 13 [1,8,0,3,0,7,11,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304444 : Forces 13 101 13 [1,8,12,3,0,7,11,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304445 : Forces 13 101 13 [1,8,0,3,12,7,11,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304446 : Forces 13 101 13 [1,8,0,3,0,7,11,10,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211855 : Forces 13 101 12 [1,8,0,3,0,7,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304444⟩, True.intro⟩, step304445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211856 : Forces 13 101 12 [1,8,0,3,0,7,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135258 : Forces 13 101 11 [1,8,0,3,0,7,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step211852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211853⟩, True.intro⟩, step211854⟩, True.intro⟩, step211855⟩, True.intro⟩, True.intro⟩, step211856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135259 : Forces 13 101 11 [1,8,0,3,0,7,0,0,5,10,4,2] [] Required := by
  refine priced 10001 [(909,p 0x65320e61e39482c418820c2),(455,p 0x4d11ce61a314824418820c2),(454,p 0x9a239cc34629020c6),(909,p 0x39ce)] ?_
  decide +kernel

theorem step75343 : Forces 13 101 10 [1,8,0,3,0,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step135254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135255⟩, True.intro⟩, step135256⟩, True.intro⟩, step135257⟩, step135258⟩, True.intro⟩, step135259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35399 : Forces 13 101 9 [1,8,0,3,0,7,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75343
  decide +kernel

theorem step35400 : Forces 13 101 9 [1,0,8,3,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(714,p 0x32629255324e61e394818a3122082),(715,p 0x32629255320e61a314818a3122082),(714,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step35401 : Forces 13 101 9 [1,0,0,3,8,7,0,0,5,0,4,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step35402 : Forces 13 101 9 [1,0,0,3,0,7,8,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step75344 : Forces 13 101 10 [1,0,0,3,0,7,0,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step211857 : Forces 13 101 12 [1,9,0,3,0,7,0,8,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211858 : Forces 13 101 12 [1,9,11,3,0,7,0,8,5,0,4,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946)] ?_
  decide +kernel

theorem step211859 : Forces 13 101 12 [1,9,0,3,11,7,0,8,5,0,4,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730839441c834518828c2),(541,p 0xc98a48c520992730839439c834518828c2),(270,p 0xc98a48c520992730739439c82c418820c2)] ?_
  decide +kernel

theorem step304447 : Forces 13 101 13 [1,9,0,3,0,7,11,8,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304448 : Forces 13 101 13 [1,9,12,3,0,7,11,8,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step304449 : Forces 13 101 13 [1,9,0,3,12,7,11,8,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step304450 : Forces 13 101 13 [1,9,0,3,0,7,11,8,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211860 : Forces 13 101 12 [1,9,0,3,0,7,11,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step304447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304448⟩, True.intro⟩, step304449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211861 : Forces 13 101 12 [1,9,0,3,0,7,0,8,5,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135260 : Forces 13 101 11 [1,9,0,3,0,7,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step211857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211858⟩, True.intro⟩, step211859⟩, True.intro⟩, step211860⟩, True.intro⟩, True.intro⟩, step211861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75345 : Forces 13 101 10 [1,9,0,3,0,7,0,8,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135260
  decide +kernel

theorem step75346 : Forces 13 101 10 [1,0,9,3,0,7,0,8,5,0,4,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a41524e622394818a3162882),(384,p 0x19314918a41324e61e394818a3162882),(385,p 0x19314914a41324e61a314814a3122082),(769,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step75347 : Forces 13 101 10 [1,0,0,3,9,7,0,8,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step75348 : Forces 13 101 10 [1,0,0,3,0,7,9,8,5,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75349 : Forces 13 101 10 [1,0,0,3,0,7,0,8,5,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step35403 : Forces 13 101 9 [1,0,0,3,0,7,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step75344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75345⟩, step75346⟩, True.intro⟩, step75347⟩, True.intro⟩, step75348⟩, True.intro⟩, True.intro⟩, step75349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35404 : Forces 13 101 9 [1,0,0,3,0,7,0,0,5,8,4,2] [] Required := by
  refine priced 10002 [(952,p 0xba649cc3c72905922082),(477,p 0xaa239cc3c62904922082),(238,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step15820 : Forces 13 101 8 [1,0,0,3,0,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step35398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35399⟩, step35400⟩, True.intro⟩, step35401⟩, True.intro⟩, step35402⟩, step35403⟩, True.intro⟩, step35404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35405 : Forces 13 101 9 [1,0,0,3,0,0,7,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step135261 : Forces 13 101 11 [1,8,0,3,0,0,7,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step211862 : Forces 13 101 12 [1,8,10,3,0,0,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step211863 : Forces 13 101 12 [1,8,10,3,11,0,7,0,5,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step211864 : Forces 13 101 12 [1,8,10,3,0,11,7,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step211865 : Forces 13 101 12 [1,8,10,3,0,0,7,11,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step211866 : Forces 13 101 12 [1,8,10,3,0,0,7,0,5,11,4,2] [] Required := by
  refine collision 0 4 8 12 22 ?_
  decide +kernel

theorem step135262 : Forces 13 101 11 [1,8,10,3,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211863⟩, step211864⟩, True.intro⟩, step211865⟩, True.intro⟩, step211866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211867 : Forces 13 101 12 [1,8,0,3,10,0,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211868 : Forces 13 101 12 [1,8,11,3,10,0,7,0,5,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304451 : Forces 13 101 13 [1,8,0,3,10,11,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304452 : Forces 13 101 13 [1,8,12,3,10,11,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step304453 : Forces 13 101 13 [1,8,0,3,10,11,7,12,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step304454 : Forces 13 101 13 [1,8,0,3,10,11,7,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211869 : Forces 13 101 12 [1,8,0,3,10,11,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304453⟩, True.intro⟩, step304454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304455 : Forces 13 101 13 [1,8,0,3,10,0,7,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304456 : Forces 13 101 13 [1,8,12,3,10,0,7,11,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step304457 : Forces 13 101 13 [1,8,0,3,10,12,7,11,5,0,4,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e3c618830c2),(237,p 0xc98a48c520628e34518828c2),(207,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step304458 : Forces 13 101 13 [1,8,0,3,10,0,7,11,5,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step211870 : Forces 13 101 12 [1,8,0,3,10,0,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304456⟩, True.intro⟩, True.intro⟩, step304457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211871 : Forces 13 101 12 [1,8,0,3,10,0,7,0,5,11,4,2] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step135263 : Forces 13 101 11 [1,8,0,3,10,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211868⟩, True.intro⟩, True.intro⟩, step211869⟩, True.intro⟩, step211870⟩, True.intro⟩, step211871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211872 : Forces 13 101 12 [1,8,0,3,0,10,7,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step304459 : Forces 13 101 13 [1,8,11,3,0,10,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step304460 : Forces 13 101 13 [1,8,11,3,12,10,7,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step304461 : Forces 13 101 13 [1,8,11,3,0,10,7,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step304462 : Forces 13 101 13 [1,8,11,3,0,10,7,0,5,12,4,2] [] Required := by
  refine collision 0 4 8 12 23 ?_
  decide +kernel

theorem step211873 : Forces 13 101 12 [1,8,11,3,0,10,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304460⟩, True.intro⟩, True.intro⟩, step304461⟩, True.intro⟩, step304462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304463 : Forces 13 101 13 [1,8,0,3,11,10,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304464 : Forces 13 101 13 [1,8,12,3,11,10,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step304465 : Forces 13 101 13 [1,8,0,3,11,10,7,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step304466 : Forces 13 101 13 [1,8,0,3,11,10,7,0,5,12,4,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step211874 : Forces 13 101 12 [1,8,0,3,11,10,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304465⟩, True.intro⟩, step304466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304467 : Forces 13 101 13 [1,8,0,3,0,10,7,11,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304468 : Forces 13 101 13 [1,8,12,3,0,10,7,11,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step304469 : Forces 13 101 13 [1,8,0,3,12,10,7,11,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step304470 : Forces 13 101 13 [1,8,0,3,0,10,7,11,5,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step211875 : Forces 13 101 12 [1,8,0,3,0,10,7,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step304467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304468⟩, True.intro⟩, step304469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211876 : Forces 13 101 12 [1,8,0,3,0,10,7,0,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135264 : Forces 13 101 11 [1,8,0,3,0,10,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step211872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211873⟩, True.intro⟩, step211874⟩, True.intro⟩, True.intro⟩, step211875⟩, True.intro⟩, step211876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211877 : Forces 13 101 12 [1,8,0,3,0,0,7,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211878 : Forces 13 101 12 [1,8,11,3,0,0,7,10,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step304471 : Forces 13 101 13 [1,8,0,3,11,0,7,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304472 : Forces 13 101 13 [1,8,12,3,11,0,7,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304473 : Forces 13 101 13 [1,8,0,3,11,12,7,10,5,0,4,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e3c618830c2),(237,p 0xc98a48c520628e34518828c2),(207,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step304474 : Forces 13 101 13 [1,8,0,3,11,0,7,10,5,12,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step211879 : Forces 13 101 12 [1,8,0,3,11,0,7,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304472⟩, True.intro⟩, True.intro⟩, step304473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304475 : Forces 13 101 13 [1,8,0,3,0,11,7,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304476 : Forces 13 101 13 [1,8,12,3,0,11,7,10,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step304477 : Forces 13 101 13 [1,8,0,3,12,11,7,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step304478 : Forces 13 101 13 [1,8,0,3,0,11,7,10,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211880 : Forces 13 101 12 [1,8,0,3,0,11,7,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step304475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304476⟩, True.intro⟩, step304477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211881 : Forces 13 101 12 [1,8,0,3,0,0,7,10,5,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135265 : Forces 13 101 11 [1,8,0,3,0,0,7,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step211877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211878⟩, True.intro⟩, step211879⟩, step211880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135266 : Forces 13 101 11 [1,8,0,3,0,0,7,0,5,10,4,2] [] Required := by
  refine priced 9998 [(769,p 0x64941c89e39482c418820c2),(769,p 0x54941c79e314824418820c2),(770,p 0x1a294a)] ?_
  decide +kernel

theorem step75350 : Forces 13 101 10 [1,8,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step135261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135262⟩, True.intro⟩, step135263⟩, step135264⟩, True.intro⟩, step135265⟩, True.intro⟩, step135266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35406 : Forces 13 101 9 [1,8,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75350
  decide +kernel

theorem step35407 : Forces 13 101 9 [1,0,8,3,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 10002 [(484,p 0x3262925c941c99e394818a3162882),(322,p 0x32629254941c99e314814a3122082),(646,p 0x3262924c941c89a314814a3122082),(161,p 0x421018c60a1082)] ?_
  decide +kernel

theorem step75351 : Forces 13 101 10 [1,0,0,3,8,0,7,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step304479 : Forces 13 101 13 [1,9,0,3,8,0,7,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304480 : Forces 13 101 13 [1,9,12,3,8,0,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step377579 : Forces 13 101 14 [1,9,0,3,8,12,7,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377580 : Forces 13 101 14 [1,9,13,3,8,12,7,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step377581 : Forces 13 101 14 [1,9,0,3,8,12,7,13,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step377582 : Forces 13 101 14 [1,9,0,3,8,12,7,0,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304481 : Forces 13 101 13 [1,9,0,3,8,12,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step377579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377581⟩, True.intro⟩, step377582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304482 : Forces 13 101 13 [1,9,0,3,8,0,7,12,5,0,4,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e4c931449883c618830c2),(237,p 0xc98a48c520628e4c8314418834518828c2),(207,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step304483 : Forces 13 101 13 [1,9,0,3,8,0,7,0,5,12,4,2] [] Required := by
  refine priced 9999 [(235,p 0x32620e4c8314418834518828c2),(118,p 0x32520e44731439882c518828c2),(941,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step211882 : Forces 13 101 12 [1,9,0,3,8,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step304479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304480⟩, True.intro⟩, True.intro⟩, step304481⟩, True.intro⟩, step304482⟩, True.intro⟩, step304483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135267 : Forces 13 101 11 [1,9,0,3,8,0,7,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step211882
  decide +kernel

theorem step75352 : Forces 13 101 10 [1,9,0,3,8,0,7,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135267
  decide +kernel

theorem step75353 : Forces 13 101 10 [1,0,9,3,8,0,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step75354 : Forces 13 101 10 [1,0,0,3,8,9,7,0,5,0,4,2] [] Required := by
  refine priced 10004 [(323,p 0x19314932620e250612828941079a3082),(752,p 0x64c52499283884185922082),(269,p 0x3262924c941c48a1082),(860,p 0xa1082)] ?_
  decide +kernel

theorem step75355 : Forces 13 101 10 [1,0,0,3,8,0,7,9,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step75356 : Forces 13 101 10 [1,0,0,3,8,0,7,0,5,9,4,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step35408 : Forces 13 101 9 [1,0,0,3,8,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step75351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75352⟩, step75353⟩, True.intro⟩, True.intro⟩, step75354⟩, True.intro⟩, step75355⟩, True.intro⟩, step75356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35409 : Forces 13 101 9 [1,0,0,3,0,8,7,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step75357 : Forces 13 101 10 [1,0,0,3,0,0,7,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step211883 : Forces 13 101 12 [1,9,0,3,0,0,7,8,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211884 : Forces 13 101 12 [1,9,11,3,0,0,7,8,5,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step211885 : Forces 13 101 12 [1,9,0,3,11,0,7,8,5,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c8314418834518828c2),(454,p 0xc98a48c520528e4c8314418834518828c2),(909,p 0x18c6)] ?_
  decide +kernel

theorem step304484 : Forces 13 101 13 [1,9,0,3,0,11,7,8,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step304485 : Forces 13 101 13 [1,9,12,3,0,11,7,8,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step304486 : Forces 13 101 13 [1,9,0,3,12,11,7,8,5,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step304487 : Forces 13 101 13 [1,9,0,3,0,11,7,8,5,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step211886 : Forces 13 101 12 [1,9,0,3,0,11,7,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step304484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304485⟩, True.intro⟩, step304486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211887 : Forces 13 101 12 [1,9,0,3,0,0,7,8,5,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135268 : Forces 13 101 11 [1,9,0,3,0,0,7,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step211883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211884⟩, True.intro⟩, step211885⟩, step211886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75358 : Forces 13 101 10 [1,9,0,3,0,0,7,8,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135268
  decide +kernel

theorem step75359 : Forces 13 101 10 [1,0,9,3,0,0,7,8,5,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c9a2394818a3162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step75360 : Forces 13 101 10 [1,0,0,3,9,0,7,8,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step75361 : Forces 13 101 10 [1,0,0,3,0,9,7,8,5,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75362 : Forces 13 101 10 [1,0,0,3,0,0,7,8,5,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step35410 : Forces 13 101 9 [1,0,0,3,0,0,7,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step75357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75358⟩, step75359⟩, True.intro⟩, step75360⟩, step75361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35411 : Forces 13 101 9 [1,0,0,3,0,0,7,0,5,8,4,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step15821 : Forces 13 101 8 [1,0,0,3,0,0,7,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step35405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35406⟩, step35407⟩, True.intro⟩, step35408⟩, step35409⟩, True.intro⟩, step35410⟩, True.intro⟩, step35411⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
