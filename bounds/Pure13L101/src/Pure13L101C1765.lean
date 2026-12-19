import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44171 : Forces 13 101 9 [2,1,0,7,0,0,0,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step44172 : Forces 13 101 9 [2,1,8,7,0,0,0,6,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44173 : Forces 13 101 9 [2,1,0,7,8,0,0,6,0,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154626 : Forces 13 101 11 [2,1,0,7,0,8,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step154627 : Forces 13 101 11 [2,1,10,7,0,8,0,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step236371 : Forces 13 101 12 [2,1,0,7,10,8,0,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step236372 : Forces 13 101 12 [2,1,11,7,10,8,0,6,0,0,4,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step236373 : Forces 13 101 12 [2,1,0,7,10,8,11,6,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step236374 : Forces 13 101 12 [2,1,0,7,10,8,0,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step331979 : Forces 13 101 13 [2,1,0,7,10,8,0,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step331980 : Forces 13 101 13 [2,1,12,7,10,8,0,6,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331981 : Forces 13 101 13 [2,1,0,7,10,8,12,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step331982 : Forces 13 101 13 [2,1,0,7,10,8,0,6,12,11,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236375 : Forces 13 101 12 [2,1,0,7,10,8,0,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step331979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331981⟩, True.intro⟩, step331982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154628 : Forces 13 101 11 [2,1,0,7,10,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236373⟩, True.intro⟩, step236374⟩, step236375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236376 : Forces 13 101 12 [2,1,0,7,0,8,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236377 : Forces 13 101 12 [2,1,11,7,0,8,10,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step236378 : Forces 13 101 12 [2,1,0,7,11,8,10,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331983 : Forces 13 101 13 [2,1,0,7,0,8,10,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331984 : Forces 13 101 13 [2,1,12,7,0,8,10,6,11,0,4,5] [] Required := by
  refine priced 10000 [(1667,p 0x314a1e2948),(1666,p 0xc528314a)] ?_
  decide +kernel

theorem step331985 : Forces 13 101 13 [2,1,0,7,12,8,10,6,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331986 : Forces 13 101 13 [2,1,0,7,0,8,10,6,11,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236379 : Forces 13 101 12 [2,1,0,7,0,8,10,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step331983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331984⟩, True.intro⟩, step331985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331987 : Forces 13 101 13 [2,1,0,7,0,8,10,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step331988 : Forces 13 101 13 [2,1,12,7,0,8,10,6,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step331989 : Forces 13 101 13 [2,1,0,7,12,8,10,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step331990 : Forces 13 101 13 [2,1,0,7,0,8,10,6,12,11,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236380 : Forces 13 101 12 [2,1,0,7,0,8,10,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step331987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331988⟩, True.intro⟩, step331989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154629 : Forces 13 101 11 [2,1,0,7,0,8,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236377⟩, True.intro⟩, step236378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236379⟩, step236380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236381 : Forces 13 101 12 [2,1,0,7,0,8,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236382 : Forces 13 101 12 [2,1,11,7,0,8,0,6,10,0,4,5] [] Required := by
  refine priced 9998 [(769,p 0xc98a48b520992730f18a40a51852882942),(769,p 0xc96a49320e61a3148),(770,p 0x739c294a)] ?_
  decide +kernel

theorem step236383 : Forces 13 101 12 [2,1,0,7,11,8,0,6,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step331991 : Forces 13 101 13 [2,1,0,7,0,8,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331992 : Forces 13 101 13 [2,1,12,7,0,8,11,6,10,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step331993 : Forces 13 101 13 [2,1,0,7,12,8,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331994 : Forces 13 101 13 [2,1,0,7,0,8,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236384 : Forces 13 101 12 [2,1,0,7,0,8,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step331991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331992⟩, True.intro⟩, step331993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236385 : Forces 13 101 12 [2,1,0,7,0,8,0,6,10,11,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154630 : Forces 13 101 11 [2,1,0,7,0,8,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step236381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236382⟩, True.intro⟩, step236383⟩, True.intro⟩, step236384⟩, True.intro⟩, True.intro⟩, step236385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236386 : Forces 13 101 12 [2,1,0,7,0,8,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236387 : Forces 13 101 12 [2,1,11,7,0,8,0,6,0,10,4,5] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step236388 : Forces 13 101 12 [2,1,0,7,11,8,0,6,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step236389 : Forces 13 101 12 [2,1,0,7,0,8,11,6,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step236390 : Forces 13 101 12 [2,1,0,7,0,8,0,6,11,10,4,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154631 : Forces 13 101 11 [2,1,0,7,0,8,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236387⟩, True.intro⟩, step236388⟩, True.intro⟩, step236389⟩, True.intro⟩, step236390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91223 : Forces 13 101 10 [2,1,0,7,0,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154627⟩, True.intro⟩, step154628⟩, True.intro⟩, step154629⟩, True.intro⟩, step154630⟩, step154631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44174 : Forces 13 101 9 [2,1,0,7,0,8,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91223
  decide +kernel

theorem step154632 : Forces 13 101 11 [2,1,0,7,0,0,8,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154633 : Forces 13 101 11 [2,1,10,7,0,0,8,6,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step236391 : Forces 13 101 12 [2,1,0,7,10,0,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236392 : Forces 13 101 12 [2,1,11,7,10,0,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step331995 : Forces 13 101 13 [2,1,0,7,10,11,8,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331996 : Forces 13 101 13 [2,1,12,7,10,11,8,6,0,0,4,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step331997 : Forces 13 101 13 [2,1,0,7,10,11,8,6,12,0,4,5] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331998 : Forces 13 101 13 [2,1,0,7,10,11,8,6,0,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236393 : Forces 13 101 12 [2,1,0,7,10,11,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step331995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331997⟩, step331998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236394 : Forces 13 101 12 [2,1,0,7,10,0,8,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step331999 : Forces 13 101 13 [2,1,0,7,10,0,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332000 : Forces 13 101 13 [2,1,12,7,10,0,8,6,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step332001 : Forces 13 101 13 [2,1,0,7,10,12,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step332002 : Forces 13 101 13 [2,1,0,7,10,0,8,6,12,11,4,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step236395 : Forces 13 101 12 [2,1,0,7,10,0,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step331999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332000⟩, True.intro⟩, True.intro⟩, step332001⟩, True.intro⟩, True.intro⟩, step332002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154634 : Forces 13 101 11 [2,1,0,7,10,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236392⟩, True.intro⟩, True.intro⟩, step236393⟩, True.intro⟩, True.intro⟩, step236394⟩, step236395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236396 : Forces 13 101 12 [2,1,0,7,0,10,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step236397 : Forces 13 101 12 [2,1,11,7,0,10,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236398 : Forces 13 101 12 [2,1,0,7,11,10,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step332003 : Forces 13 101 13 [2,1,0,7,0,10,8,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332004 : Forces 13 101 13 [2,1,12,7,0,10,8,6,11,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step332005 : Forces 13 101 13 [2,1,0,7,12,10,8,6,11,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step332006 : Forces 13 101 13 [2,1,0,7,0,10,8,6,11,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236399 : Forces 13 101 12 [2,1,0,7,0,10,8,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step332003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332004⟩, True.intro⟩, step332005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332007 : Forces 13 101 13 [2,1,0,7,0,10,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332008 : Forces 13 101 13 [2,1,12,7,0,10,8,6,0,11,4,5] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step395578 : Forces 13 101 14 [2,1,0,7,12,10,8,6,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395579 : Forces 13 101 14 [2,1,13,7,12,10,8,6,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step395580 : Forces 13 101 14 [2,1,0,7,12,10,8,6,13,11,4,5] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step332009 : Forces 13 101 13 [2,1,0,7,12,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step395578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332010 : Forces 13 101 13 [2,1,0,7,0,10,8,6,12,11,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236400 : Forces 13 101 12 [2,1,0,7,0,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332008⟩, True.intro⟩, step332009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154635 : Forces 13 101 11 [2,1,0,7,0,10,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236397⟩, True.intro⟩, step236398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236399⟩, step236400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154636 : Forces 13 101 11 [2,1,0,7,0,0,8,6,10,0,4,5] [] Required := by
  refine priced 33 [(1,p 0x19314918a40b51c9a239482c518828c2),(2,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step154637 : Forces 13 101 11 [2,1,0,7,0,0,8,6,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step91224 : Forces 13 101 10 [2,1,0,7,0,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154633⟩, True.intro⟩, step154634⟩, step154635⟩, True.intro⟩, True.intro⟩, step154636⟩, step154637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44175 : Forces 13 101 9 [2,1,0,7,0,0,8,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91224
  decide +kernel

theorem step44176 : Forces 13 101 9 [2,1,0,7,0,0,0,6,8,0,4,5] [] Required := by
  refine priced 10002 [(641,p 0x3262923148269a239482c518828c2),(128,p 0x32629231482699e31482c518828c2),(257,p 0x3262922d482699e31482c518828c2),(128,p 0x3262922d482699a314824418820c2),(769,p 0x1e318c)] ?_
  decide +kernel

theorem step154638 : Forces 13 101 11 [2,1,0,7,0,0,0,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step154639 : Forces 13 101 11 [2,1,10,7,0,0,0,6,0,8,4,5] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step154640 : Forces 13 101 11 [2,1,0,7,10,0,0,6,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step236401 : Forces 13 101 12 [2,1,0,7,0,10,0,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step236402 : Forces 13 101 12 [2,1,11,7,0,10,0,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395581 : Forces 13 101 14 [2,1,0,7,11,10,0,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step395582 : Forces 13 101 14 [2,1,13,7,11,10,0,6,0,8,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step428909 : Forces 13 101 15 [2,1,0,7,11,10,13,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428910 : Forces 13 101 15 [2,1,14,7,11,10,13,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428911 : Forces 13 101 15 [2,1,0,7,11,10,13,6,14,8,4,5] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step395583 : Forces 13 101 14 [2,1,0,7,11,10,13,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step428909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395584 : Forces 13 101 14 [2,1,0,7,11,10,0,6,13,8,4,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step332011 : Forces 13 101 13 [2,1,0,7,11,10,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step395581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395583⟩, True.intro⟩, step395584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236403 : Forces 13 101 12 [2,1,0,7,11,10,0,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step332011
  decide +kernel

theorem step236404 : Forces 13 101 12 [2,1,0,7,0,10,11,6,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step236405 : Forces 13 101 12 [2,1,0,7,0,10,0,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step154641 : Forces 13 101 11 [2,1,0,7,0,10,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step236401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236402⟩, True.intro⟩, step236403⟩, True.intro⟩, step236404⟩, True.intro⟩, step236405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236406 : Forces 13 101 12 [2,1,0,7,0,0,10,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step236407 : Forces 13 101 12 [2,1,11,7,0,0,10,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395585 : Forces 13 101 14 [2,1,0,7,11,0,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395586 : Forces 13 101 14 [2,1,13,7,11,0,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step428912 : Forces 13 101 15 [2,1,0,7,11,13,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428913 : Forces 13 101 15 [2,1,14,7,11,13,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428914 : Forces 13 101 15 [2,1,0,7,11,13,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step395587 : Forces 13 101 14 [2,1,0,7,11,13,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step428912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395588 : Forces 13 101 14 [2,1,0,7,11,0,10,6,13,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step332012 : Forces 13 101 13 [2,1,0,7,11,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step395585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395586⟩, True.intro⟩, True.intro⟩, step395587⟩, True.intro⟩, True.intro⟩, step395588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236408 : Forces 13 101 12 [2,1,0,7,11,0,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step332012
  decide +kernel

theorem step395589 : Forces 13 101 14 [2,1,0,7,0,11,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step395590 : Forces 13 101 14 [2,1,13,7,0,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step428915 : Forces 13 101 15 [2,1,0,7,13,11,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428916 : Forces 13 101 15 [2,1,14,7,13,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428917 : Forces 13 101 15 [2,1,0,7,13,11,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step395591 : Forces 13 101 14 [2,1,0,7,13,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step428915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395592 : Forces 13 101 14 [2,1,0,7,0,11,10,6,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step332013 : Forces 13 101 13 [2,1,0,7,0,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step395589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395590⟩, True.intro⟩, step395591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236409 : Forces 13 101 12 [2,1,0,7,0,11,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step332013
  decide +kernel

theorem step236410 : Forces 13 101 12 [2,1,0,7,0,0,10,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step154642 : Forces 13 101 11 [2,1,0,7,0,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step236406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236407⟩, True.intro⟩, step236408⟩, step236409⟩, True.intro⟩, True.intro⟩, step236410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154643 : Forces 13 101 11 [2,1,0,7,0,0,0,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step91225 : Forces 13 101 10 [2,1,0,7,0,0,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step154638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154639⟩, True.intro⟩, step154640⟩, step154641⟩, step154642⟩, True.intro⟩, step154643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44177 : Forces 13 101 9 [2,1,0,7,0,0,0,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91225
  decide +kernel

theorem step19682 : Forces 13 101 8 [2,1,0,7,0,0,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step44171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44172⟩, True.intro⟩, step44173⟩, step44174⟩, step44175⟩, True.intro⟩, step44176⟩, step44177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44178 : Forces 13 101 9 [2,1,0,0,7,0,0,6,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step44179 : Forces 13 101 9 [2,1,8,0,7,0,0,6,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44180 : Forces 13 101 9 [2,1,0,8,7,0,0,6,0,0,4,5] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step154644 : Forces 13 101 11 [2,1,0,0,7,8,0,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step154645 : Forces 13 101 11 [2,1,10,0,7,8,0,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step154646 : Forces 13 101 11 [2,1,0,10,7,8,0,6,0,0,4,5] [] Required := by
  refine priced 9997 [(417,p 0x1964c4a0b92730939441c834618830c2),(416,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step236411 : Forces 13 101 12 [2,1,0,0,7,8,10,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236412 : Forces 13 101 12 [2,1,11,0,7,8,10,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step236413 : Forces 13 101 12 [2,1,0,11,7,8,10,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step332014 : Forces 13 101 13 [2,1,0,0,7,8,10,6,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332015 : Forces 13 101 13 [2,1,12,0,7,8,10,6,11,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332016 : Forces 13 101 13 [2,1,0,12,7,8,10,6,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332017 : Forces 13 101 13 [2,1,0,0,7,8,10,6,11,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236414 : Forces 13 101 12 [2,1,0,0,7,8,10,6,11,0,4,5] [] Required := by
  refine splitGap ?_ step332014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332015⟩, step332016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236415 : Forces 13 101 12 [2,1,0,0,7,8,10,6,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154647 : Forces 13 101 11 [2,1,0,0,7,8,10,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236412⟩, step236413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236414⟩, step236415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236416 : Forces 13 101 12 [2,1,0,0,7,8,0,6,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step236417 : Forces 13 101 12 [2,1,11,0,7,8,0,6,10,0,4,5] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step236418 : Forces 13 101 12 [2,1,0,11,7,8,0,6,10,0,4,5] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520b92730939441c834618830c2),(416,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step332018 : Forces 13 101 13 [2,1,0,0,7,8,11,6,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332019 : Forces 13 101 13 [2,1,12,0,7,8,11,6,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332020 : Forces 13 101 13 [2,1,0,12,7,8,11,6,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step332021 : Forces 13 101 13 [2,1,0,0,7,8,11,6,10,12,4,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step236419 : Forces 13 101 12 [2,1,0,0,7,8,11,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step332018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332019⟩, step332020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236420 : Forces 13 101 12 [2,1,0,0,7,8,0,6,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step154648 : Forces 13 101 11 [2,1,0,0,7,8,0,6,10,0,4,5] [] Required := by
  refine splitGap ?_ step236416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236417⟩, step236418⟩, True.intro⟩, True.intro⟩, step236419⟩, True.intro⟩, True.intro⟩, step236420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236421 : Forces 13 101 12 [2,1,0,0,7,8,0,6,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step236422 : Forces 13 101 12 [2,1,11,0,7,8,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step332022 : Forces 13 101 13 [2,1,0,11,7,8,0,6,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332023 : Forces 13 101 13 [2,1,12,11,7,8,0,6,0,10,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332024 : Forces 13 101 13 [2,1,0,11,7,8,12,6,0,10,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step332025 : Forces 13 101 13 [2,1,0,11,7,8,0,6,12,10,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step236423 : Forces 13 101 12 [2,1,0,11,7,8,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step332022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332024⟩, True.intro⟩, step332025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236424 : Forces 13 101 12 [2,1,0,0,7,8,11,6,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step332026 : Forces 13 101 13 [2,1,0,0,7,8,0,6,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332027 : Forces 13 101 13 [2,1,12,0,7,8,0,6,11,10,4,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332028 : Forces 13 101 13 [2,1,0,12,7,8,0,6,11,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step332029 : Forces 13 101 13 [2,1,0,0,7,8,12,6,11,10,4,5] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step236425 : Forces 13 101 12 [2,1,0,0,7,8,0,6,11,10,4,5] [] Required := by
  refine splitGap ?_ step332026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332027⟩, step332028⟩, True.intro⟩, True.intro⟩, step332029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154649 : Forces 13 101 11 [2,1,0,0,7,8,0,6,0,10,4,5] [] Required := by
  refine splitGap ?_ step236421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236422⟩, step236423⟩, True.intro⟩, True.intro⟩, step236424⟩, True.intro⟩, step236425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91226 : Forces 13 101 10 [2,1,0,0,7,8,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154645⟩, step154646⟩, True.intro⟩, True.intro⟩, step154647⟩, True.intro⟩, step154648⟩, step154649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44181 : Forces 13 101 9 [2,1,0,0,7,8,0,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91226
  decide +kernel

theorem step154650 : Forces 13 101 11 [2,1,0,0,7,0,8,6,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154651 : Forces 13 101 11 [2,1,10,0,7,0,8,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step236426 : Forces 13 101 12 [2,1,0,10,7,0,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step236427 : Forces 13 101 12 [2,1,11,10,7,0,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step332030 : Forces 13 101 13 [2,1,0,10,7,11,8,6,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step332031 : Forces 13 101 13 [2,1,12,10,7,11,8,6,0,0,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step332032 : Forces 13 101 13 [2,1,0,10,7,11,8,6,12,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step395593 : Forces 13 101 14 [2,1,0,10,7,11,8,6,0,12,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395594 : Forces 13 101 14 [2,1,13,10,7,11,8,6,0,12,4,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step395595 : Forces 13 101 14 [2,1,0,10,7,11,8,6,13,12,4,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step332033 : Forces 13 101 13 [2,1,0,10,7,11,8,6,0,12,4,5] [] Required := by
  refine splitGap ?_ step395593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236428 : Forces 13 101 12 [2,1,0,10,7,11,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step332030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332032⟩, step332033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236429 : Forces 13 101 12 [2,1,0,10,7,0,8,6,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step332034 : Forces 13 101 13 [2,1,0,10,7,0,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332035 : Forces 13 101 13 [2,1,12,10,7,0,8,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332036 : Forces 13 101 13 [2,1,0,10,7,12,8,6,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step332037 : Forces 13 101 13 [2,1,0,10,7,0,8,6,12,11,4,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step236430 : Forces 13 101 12 [2,1,0,10,7,0,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332035⟩, True.intro⟩, True.intro⟩, step332036⟩, True.intro⟩, True.intro⟩, step332037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154652 : Forces 13 101 11 [2,1,0,10,7,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236427⟩, True.intro⟩, True.intro⟩, step236428⟩, True.intro⟩, True.intro⟩, step236429⟩, step236430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236431 : Forces 13 101 12 [2,1,0,0,7,10,8,6,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step236432 : Forces 13 101 12 [2,1,11,0,7,10,8,6,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step236433 : Forces 13 101 12 [2,1,0,11,7,10,8,6,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step236434 : Forces 13 101 12 [2,1,0,0,7,10,8,6,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step332038 : Forces 13 101 13 [2,1,0,0,7,10,8,6,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step332039 : Forces 13 101 13 [2,1,12,0,7,10,8,6,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step395596 : Forces 13 101 14 [2,1,0,12,7,10,8,6,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395597 : Forces 13 101 14 [2,1,13,12,7,10,8,6,0,11,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step395598 : Forces 13 101 14 [2,1,0,12,7,10,8,6,13,11,4,5] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step332040 : Forces 13 101 13 [2,1,0,12,7,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step395596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332041 : Forces 13 101 13 [2,1,0,0,7,10,8,6,12,11,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step236435 : Forces 13 101 12 [2,1,0,0,7,10,8,6,0,11,4,5] [] Required := by
  refine splitGap ?_ step332038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332039⟩, step332040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154653 : Forces 13 101 11 [2,1,0,0,7,10,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step236431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236432⟩, step236433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236434⟩, step236435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154654 : Forces 13 101 11 [2,1,0,0,7,0,8,6,10,0,4,5] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step154655 : Forces 13 101 11 [2,1,0,0,7,0,8,6,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step91227 : Forces 13 101 10 [2,1,0,0,7,0,8,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step154650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154651⟩, step154652⟩, True.intro⟩, step154653⟩, True.intro⟩, True.intro⟩, step154654⟩, step154655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44182 : Forces 13 101 9 [2,1,0,0,7,0,8,6,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91227
  decide +kernel

theorem step44183 : Forces 13 101 9 [2,1,0,0,7,0,0,6,8,0,4,5] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step154656 : Forces 13 101 11 [2,1,0,0,7,0,0,6,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step154657 : Forces 13 101 11 [2,1,10,0,7,0,0,6,0,8,4,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step154658 : Forces 13 101 11 [2,1,0,10,7,0,0,6,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step154659 : Forces 13 101 11 [2,1,0,0,7,10,0,6,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step236436 : Forces 13 101 12 [2,1,0,0,7,0,10,6,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step236437 : Forces 13 101 12 [2,1,11,0,7,0,10,6,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step395599 : Forces 13 101 14 [2,1,0,11,7,0,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395600 : Forces 13 101 14 [2,1,13,11,7,0,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step428918 : Forces 13 101 15 [2,1,0,11,7,13,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428919 : Forces 13 101 15 [2,1,14,11,7,13,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428920 : Forces 13 101 15 [2,1,0,11,7,13,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step395601 : Forces 13 101 14 [2,1,0,11,7,13,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step428918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395602 : Forces 13 101 14 [2,1,0,11,7,0,10,6,13,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step332042 : Forces 13 101 13 [2,1,0,11,7,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step395599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395600⟩, True.intro⟩, True.intro⟩, step395601⟩, True.intro⟩, True.intro⟩, step395602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236438 : Forces 13 101 12 [2,1,0,11,7,0,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step332042
  decide +kernel

theorem step395603 : Forces 13 101 14 [2,1,0,0,7,11,10,6,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step395604 : Forces 13 101 14 [2,1,13,0,7,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step428921 : Forces 13 101 15 [2,1,0,13,7,11,10,6,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428922 : Forces 13 101 15 [2,1,14,13,7,11,10,6,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428923 : Forces 13 101 15 [2,1,0,13,7,11,10,6,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step395605 : Forces 13 101 14 [2,1,0,13,7,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step428921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395606 : Forces 13 101 14 [2,1,0,0,7,11,10,6,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step332043 : Forces 13 101 13 [2,1,0,0,7,11,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step395603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395604⟩, step395605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236439 : Forces 13 101 12 [2,1,0,0,7,11,10,6,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step332043
  decide +kernel

theorem step236440 : Forces 13 101 12 [2,1,0,0,7,0,10,6,11,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step154660 : Forces 13 101 11 [2,1,0,0,7,0,10,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step236436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236437⟩, step236438⟩, True.intro⟩, step236439⟩, True.intro⟩, True.intro⟩, step236440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154661 : Forces 13 101 11 [2,1,0,0,7,0,0,6,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step91228 : Forces 13 101 10 [2,1,0,0,7,0,0,6,0,8,4,5] [] Required := by
  refine splitGap ?_ step154656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154657⟩, step154658⟩, True.intro⟩, step154659⟩, step154660⟩, True.intro⟩, step154661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44184 : Forces 13 101 9 [2,1,0,0,7,0,0,6,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91228
  decide +kernel

theorem step19683 : Forces 13 101 8 [2,1,0,0,7,0,0,6,0,0,4,5] [] Required := by
  refine splitGap ?_ step44178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44179⟩, step44180⟩, True.intro⟩, step44181⟩, step44182⟩, True.intro⟩, step44183⟩, step44184⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
