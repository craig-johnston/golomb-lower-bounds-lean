import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32944 : Forces 13 101 9 [1,3,0,0,7,0,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step32945 : Forces 13 101 9 [1,3,8,0,7,0,6,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step70668 : Forces 13 101 10 [1,3,0,8,7,0,6,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70669 : Forces 13 101 10 [1,3,9,8,7,0,6,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step70670 : Forces 13 101 10 [1,3,0,8,7,9,6,5,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step70671 : Forces 13 101 10 [1,3,0,8,7,0,6,5,9,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step128417 : Forces 13 101 11 [1,3,0,8,7,0,6,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128418 : Forces 13 101 11 [1,3,10,8,7,0,6,5,0,9,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128419 : Forces 13 101 11 [1,3,0,8,7,10,6,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128420 : Forces 13 101 11 [1,3,0,8,7,0,6,5,10,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step371811 : Forces 13 101 14 [1,3,0,8,7,0,6,5,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371812 : Forces 13 101 14 [1,3,13,8,7,0,6,5,0,9,10,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step371813 : Forces 13 101 14 [1,3,0,8,7,13,6,5,0,9,10,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step371814 : Forces 13 101 14 [1,3,0,8,7,0,6,5,13,9,10,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step293579 : Forces 13 101 13 [1,3,0,8,7,0,6,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step371811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371812⟩, True.intro⟩, True.intro⟩, step371813⟩, True.intro⟩, True.intro⟩, step371814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202959 : Forces 13 101 12 [1,3,0,8,7,0,6,5,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step293579
  decide +kernel

theorem step128421 : Forces 13 101 11 [1,3,0,8,7,0,6,5,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step202959
  decide +kernel

theorem step70672 : Forces 13 101 10 [1,3,0,8,7,0,6,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128418⟩, True.intro⟩, True.intro⟩, step128419⟩, True.intro⟩, True.intro⟩, step128420⟩, True.intro⟩, step128421⟩, True.intro⟩
  decide +kernel

theorem step70673 : Forces 13 101 10 [1,3,0,8,7,0,6,5,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32946 : Forces 13 101 9 [1,3,0,8,7,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70669⟩, True.intro⟩, True.intro⟩, step70670⟩, True.intro⟩, True.intro⟩, step70671⟩, step70672⟩, step70673⟩, True.intro⟩
  decide +kernel

theorem step32947 : Forces 13 101 9 [1,3,0,0,7,8,6,5,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32948 : Forces 13 101 9 [1,3,0,0,7,0,6,5,8,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step70674 : Forces 13 101 10 [1,3,0,0,7,0,6,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128422 : Forces 13 101 11 [1,3,9,0,7,0,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step128423 : Forces 13 101 11 [1,3,9,10,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128424 : Forces 13 101 11 [1,3,9,0,7,10,6,5,0,8,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128425 : Forces 13 101 11 [1,3,9,0,7,0,6,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step128426 : Forces 13 101 11 [1,3,9,0,7,0,6,5,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step70675 : Forces 13 101 10 [1,3,9,0,7,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128423⟩, True.intro⟩, step128424⟩, True.intro⟩, True.intro⟩, step128425⟩, True.intro⟩, step128426⟩, True.intro⟩
  decide +kernel

theorem step128427 : Forces 13 101 11 [1,3,0,9,7,0,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128428 : Forces 13 101 11 [1,3,10,9,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128429 : Forces 13 101 11 [1,3,0,9,7,10,6,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step128430 : Forces 13 101 11 [1,3,0,9,7,0,6,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371815 : Forces 13 101 14 [1,3,0,9,7,0,6,5,0,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371816 : Forces 13 101 14 [1,3,13,9,7,0,6,5,0,8,10,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step371817 : Forces 13 101 14 [1,3,0,9,7,13,6,5,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step371818 : Forces 13 101 14 [1,3,0,9,7,0,6,5,13,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step293580 : Forces 13 101 13 [1,3,0,9,7,0,6,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step371815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371816⟩, True.intro⟩, True.intro⟩, step371817⟩, True.intro⟩, True.intro⟩, step371818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202960 : Forces 13 101 12 [1,3,0,9,7,0,6,5,0,8,10,2] [] Required := by
  refine advance 10 12 ?_ step293580
  decide +kernel

theorem step128431 : Forces 13 101 11 [1,3,0,9,7,0,6,5,0,8,10,2] [] Required := by
  refine advance 6 8 ?_ step202960
  decide +kernel

theorem step70676 : Forces 13 101 10 [1,3,0,9,7,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128428⟩, True.intro⟩, True.intro⟩, step128429⟩, True.intro⟩, True.intro⟩, step128430⟩, True.intro⟩, step128431⟩, True.intro⟩
  decide +kernel

theorem step128432 : Forces 13 101 11 [1,3,0,0,7,9,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128433 : Forces 13 101 11 [1,3,10,0,7,9,6,5,0,8,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128434 : Forces 13 101 11 [1,3,0,10,7,9,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128435 : Forces 13 101 11 [1,3,0,0,7,9,6,5,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step128436 : Forces 13 101 11 [1,3,0,0,7,9,6,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step70677 : Forces 13 101 10 [1,3,0,0,7,9,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128433⟩, step128434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128435⟩, True.intro⟩, step128436⟩, True.intro⟩
  decide +kernel

theorem step70678 : Forces 13 101 10 [1,3,0,0,7,0,6,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step70679 : Forces 13 101 10 [1,3,0,0,7,0,6,5,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32949 : Forces 13 101 9 [1,3,0,0,7,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70675⟩, step70676⟩, True.intro⟩, step70677⟩, True.intro⟩, True.intro⟩, step70678⟩, True.intro⟩, step70679⟩, True.intro⟩
  decide +kernel

theorem step70680 : Forces 13 101 10 [1,3,0,0,7,0,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70681 : Forces 13 101 10 [1,3,9,0,7,0,6,5,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step293581 : Forces 13 101 13 [1,3,0,9,7,0,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293582 : Forces 13 101 13 [1,3,12,9,7,0,6,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step371819 : Forces 13 101 14 [1,3,0,9,7,12,6,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371820 : Forces 13 101 14 [1,3,13,9,7,12,6,5,0,0,8,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step371821 : Forces 13 101 14 [1,3,0,9,7,12,6,5,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371822 : Forces 13 101 14 [1,3,0,9,7,12,6,5,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step293583 : Forces 13 101 13 [1,3,0,9,7,12,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371821⟩, step371822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371823 : Forces 13 101 14 [1,3,0,9,7,0,6,5,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371824 : Forces 13 101 14 [1,3,13,9,7,0,6,5,12,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step371825 : Forces 13 101 14 [1,3,0,9,7,13,6,5,12,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371826 : Forces 13 101 14 [1,3,0,9,7,0,6,5,12,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293584 : Forces 13 101 13 [1,3,0,9,7,0,6,5,12,0,8,2] [] Required := by
  refine splitGap ?_ step371823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371824⟩, True.intro⟩, True.intro⟩, step371825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371827 : Forces 13 101 14 [1,3,0,9,7,0,6,5,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371828 : Forces 13 101 14 [1,3,13,9,7,0,6,5,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step371829 : Forces 13 101 14 [1,3,0,9,7,13,6,5,0,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step415457 : Forces 13 101 15 [1,3,0,9,7,0,6,5,13,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415458 : Forces 13 101 15 [1,3,14,9,7,0,6,5,13,12,8,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step415459 : Forces 13 101 15 [1,3,0,9,7,14,6,5,13,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step371830 : Forces 13 101 14 [1,3,0,9,7,0,6,5,13,12,8,2] [] Required := by
  refine splitGap ?_ step415457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415458⟩, True.intro⟩, True.intro⟩, step415459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293585 : Forces 13 101 13 [1,3,0,9,7,0,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step371827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371828⟩, True.intro⟩, True.intro⟩, step371829⟩, True.intro⟩, True.intro⟩, step371830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202961 : Forces 13 101 12 [1,3,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293582⟩, True.intro⟩, True.intro⟩, step293583⟩, True.intro⟩, True.intro⟩, step293584⟩, step293585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128437 : Forces 13 101 11 [1,3,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202961
  decide +kernel

theorem step70682 : Forces 13 101 10 [1,3,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128437
  decide +kernel

theorem step293586 : Forces 13 101 13 [1,3,0,0,7,9,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step293587 : Forces 13 101 13 [1,3,12,0,7,9,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step371831 : Forces 13 101 14 [1,3,0,12,7,9,6,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371832 : Forces 13 101 14 [1,3,13,12,7,9,6,5,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step371833 : Forces 13 101 14 [1,3,0,12,7,9,6,5,13,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step415460 : Forces 13 101 15 [1,3,0,12,7,9,6,5,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415461 : Forces 13 101 15 [1,3,14,12,7,9,6,5,0,13,8,2] [] Required := by
  refine priced 1 [(1,p 0x4a52)] ?_
  decide +kernel

theorem step415462 : Forces 13 101 15 [1,3,0,12,7,9,6,5,14,13,8,2] [] Required := by
  refine collision 4 8 8 10 27 ?_
  decide +kernel

theorem step371834 : Forces 13 101 14 [1,3,0,12,7,9,6,5,0,13,8,2] [] Required := by
  refine splitGap ?_ step415460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293588 : Forces 13 101 13 [1,3,0,12,7,9,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371833⟩, step371834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293589 : Forces 13 101 13 [1,3,0,0,7,9,6,5,12,0,8,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5246290314714a3133c618830c2),(1363,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293590 : Forces 13 101 13 [1,3,0,0,7,9,6,5,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step202962 : Forces 13 101 12 [1,3,0,0,7,9,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293587⟩, step293588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293589⟩, step293590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128438 : Forces 13 101 11 [1,3,0,0,7,9,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202962
  decide +kernel

theorem step70683 : Forces 13 101 10 [1,3,0,0,7,9,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128438
  decide +kernel

theorem step293591 : Forces 13 101 13 [1,3,0,0,7,0,6,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step293592 : Forces 13 101 13 [1,3,12,0,7,0,6,5,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step371835 : Forces 13 101 14 [1,3,0,12,7,0,6,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step436953 : Forces 13 101 16 [1,3,13,12,7,0,6,5,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436954 : Forces 13 101 16 [1,3,13,12,7,15,6,5,9,0,8,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step436955 : Forces 13 101 16 [1,3,13,12,7,0,6,5,9,15,8,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step415463 : Forces 13 101 15 [1,3,13,12,7,0,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step436953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371836 : Forces 13 101 14 [1,3,13,12,7,0,6,5,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step415463
  decide +kernel

theorem step371837 : Forces 13 101 14 [1,3,0,12,7,13,6,5,9,0,8,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step371838 : Forces 13 101 14 [1,3,0,12,7,0,6,5,9,13,8,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step293593 : Forces 13 101 13 [1,3,0,12,7,0,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371836⟩, True.intro⟩, True.intro⟩, step371837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371839 : Forces 13 101 14 [1,3,0,0,7,12,6,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371840 : Forces 13 101 14 [1,3,13,0,7,12,6,5,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step371841 : Forces 13 101 14 [1,3,0,13,7,12,6,5,9,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step371842 : Forces 13 101 14 [1,3,0,0,7,12,6,5,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step293594 : Forces 13 101 13 [1,3,0,0,7,12,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371840⟩, step371841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293595 : Forces 13 101 13 [1,3,0,0,7,0,6,5,9,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step202963 : Forces 13 101 12 [1,3,0,0,7,0,6,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293592⟩, step293593⟩, True.intro⟩, step293594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128439 : Forces 13 101 11 [1,3,0,0,7,0,6,5,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202963
  decide +kernel

theorem step70684 : Forces 13 101 10 [1,3,0,0,7,0,6,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128439
  decide +kernel

theorem step293596 : Forces 13 101 13 [1,3,0,0,7,0,6,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step371843 : Forces 13 101 14 [1,3,12,0,7,0,6,5,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step415464 : Forces 13 101 15 [1,3,12,13,7,0,6,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step415465 : Forces 13 101 15 [1,3,12,13,7,14,6,5,0,9,8,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step415466 : Forces 13 101 15 [1,3,12,13,7,0,6,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371844 : Forces 13 101 14 [1,3,12,13,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step415464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415465⟩, True.intro⟩, True.intro⟩, step415466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371845 : Forces 13 101 14 [1,3,12,0,7,13,6,5,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step415467 : Forces 13 101 15 [1,3,12,0,7,0,6,5,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step415468 : Forces 13 101 15 [1,3,12,14,7,0,6,5,13,9,8,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step415469 : Forces 13 101 15 [1,3,12,0,7,14,6,5,13,9,8,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step371846 : Forces 13 101 14 [1,3,12,0,7,0,6,5,13,9,8,2] [] Required := by
  refine splitGap ?_ step415467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415468⟩, True.intro⟩, step415469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293597 : Forces 13 101 13 [1,3,12,0,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step371843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371844⟩, True.intro⟩, step371845⟩, True.intro⟩, True.intro⟩, step371846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293598 : Forces 13 101 13 [1,3,0,12,7,0,6,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293599 : Forces 13 101 13 [1,3,0,0,7,12,6,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step293600 : Forces 13 101 13 [1,3,0,0,7,0,6,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202964 : Forces 13 101 12 [1,3,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293597⟩, step293598⟩, True.intro⟩, step293599⟩, True.intro⟩, True.intro⟩, step293600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128440 : Forces 13 101 11 [1,3,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step202964
  decide +kernel

theorem step70685 : Forces 13 101 10 [1,3,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128440
  decide +kernel

theorem step32950 : Forces 13 101 9 [1,3,0,0,7,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70681⟩, step70682⟩, True.intro⟩, step70683⟩, True.intro⟩, True.intro⟩, step70684⟩, step70685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14606 : Forces 13 101 8 [1,3,0,0,7,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32945⟩, step32946⟩, True.intro⟩, step32947⟩, True.intro⟩, True.intro⟩, step32948⟩, step32949⟩, step32950⟩, True.intro⟩
  decide +kernel

theorem step32951 : Forces 13 101 9 [1,3,0,0,0,7,6,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step32952 : Forces 13 101 9 [1,3,8,0,0,7,6,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step70686 : Forces 13 101 10 [1,3,0,8,0,7,6,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step70687 : Forces 13 101 10 [1,3,9,8,0,7,6,5,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step70688 : Forces 13 101 10 [1,3,0,8,9,7,6,5,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step70689 : Forces 13 101 10 [1,3,0,8,0,7,6,5,9,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step128441 : Forces 13 101 11 [1,3,0,8,0,7,6,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128442 : Forces 13 101 11 [1,3,10,8,0,7,6,5,0,9,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step128443 : Forces 13 101 11 [1,3,0,8,10,7,6,5,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step128444 : Forces 13 101 11 [1,3,0,8,0,7,6,5,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step415470 : Forces 13 101 15 [1,3,0,8,0,7,6,5,0,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415471 : Forces 13 101 15 [1,3,14,8,0,7,6,5,0,9,10,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step415472 : Forces 13 101 15 [1,3,0,8,14,7,6,5,0,9,10,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step415473 : Forces 13 101 15 [1,3,0,8,0,7,6,5,14,9,10,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371847 : Forces 13 101 14 [1,3,0,8,0,7,6,5,0,9,10,2] [] Required := by
  refine splitGap ?_ step415470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415471⟩, True.intro⟩, step415472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293601 : Forces 13 101 13 [1,3,0,8,0,7,6,5,0,9,10,2] [] Required := by
  refine advance 5 7 ?_ step371847
  decide +kernel

theorem step202965 : Forces 13 101 12 [1,3,0,8,0,7,6,5,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step293601
  decide +kernel

theorem step128445 : Forces 13 101 11 [1,3,0,8,0,7,6,5,0,9,10,2] [] Required := by
  refine advance 6 8 ?_ step202965
  decide +kernel

theorem step70690 : Forces 13 101 10 [1,3,0,8,0,7,6,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128442⟩, True.intro⟩, step128443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128444⟩, True.intro⟩, step128445⟩, True.intro⟩
  decide +kernel

theorem step70691 : Forces 13 101 10 [1,3,0,8,0,7,6,5,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32953 : Forces 13 101 9 [1,3,0,8,0,7,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70687⟩, True.intro⟩, step70688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70689⟩, step70690⟩, step70691⟩, True.intro⟩
  decide +kernel

theorem step32954 : Forces 13 101 9 [1,3,0,0,8,7,6,5,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32955 : Forces 13 101 9 [1,3,0,0,0,7,6,5,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step70692 : Forces 13 101 10 [1,3,0,0,0,7,6,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70693 : Forces 13 101 10 [1,3,9,0,0,7,6,5,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step128446 : Forces 13 101 11 [1,3,0,9,0,7,6,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128447 : Forces 13 101 11 [1,3,10,9,0,7,6,5,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step128448 : Forces 13 101 11 [1,3,0,9,10,7,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128449 : Forces 13 101 11 [1,3,0,9,0,7,6,5,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step128450 : Forces 13 101 11 [1,3,0,9,0,7,6,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step70694 : Forces 13 101 10 [1,3,0,9,0,7,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128447⟩, True.intro⟩, step128448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128449⟩, True.intro⟩, step128450⟩, True.intro⟩
  decide +kernel

theorem step70695 : Forces 13 101 10 [1,3,0,0,9,7,6,5,0,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a0524e292612929134618830c2),(833,p 0x64c5a8a92940d1c318818c2),(417,p 0x64c5a8a92940b1c318818c2),(416,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step70696 : Forces 13 101 10 [1,3,0,0,0,7,6,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step70697 : Forces 13 101 10 [1,3,0,0,0,7,6,5,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32956 : Forces 13 101 9 [1,3,0,0,0,7,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70693⟩, step70694⟩, step70695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70696⟩, True.intro⟩, step70697⟩, True.intro⟩
  decide +kernel

theorem step70698 : Forces 13 101 10 [1,3,0,0,0,7,6,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step70699 : Forces 13 101 10 [1,3,9,0,0,7,6,5,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step293602 : Forces 13 101 13 [1,3,0,9,0,7,6,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step293603 : Forces 13 101 13 [1,3,12,9,0,7,6,5,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step415474 : Forces 13 101 15 [1,3,0,9,12,7,6,5,0,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step415475 : Forces 13 101 15 [1,3,14,9,12,7,6,5,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step415476 : Forces 13 101 15 [1,3,0,9,12,7,6,5,14,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step436956 : Forces 13 101 16 [1,3,0,9,12,7,6,5,0,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436957 : Forces 13 101 16 [1,3,15,9,12,7,6,5,0,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436958 : Forces 13 101 16 [1,3,0,9,12,7,6,5,15,14,8,2] [] Required := by
  refine collision 3 8 8 12 39 ?_
  decide +kernel

theorem step415477 : Forces 13 101 15 [1,3,0,9,12,7,6,5,0,14,8,2] [] Required := by
  refine splitGap ?_ step436956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371848 : Forces 13 101 14 [1,3,0,9,12,7,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step415474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415476⟩, step415477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293604 : Forces 13 101 13 [1,3,0,9,12,7,6,5,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step371848
  decide +kernel

theorem step415478 : Forces 13 101 15 [1,3,0,9,0,7,6,5,12,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415479 : Forces 13 101 15 [1,3,14,9,0,7,6,5,12,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step415480 : Forces 13 101 15 [1,3,0,9,14,7,6,5,12,0,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step436959 : Forces 13 101 16 [1,3,0,9,0,7,6,5,12,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436960 : Forces 13 101 16 [1,3,15,9,0,7,6,5,12,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436961 : Forces 13 101 16 [1,3,0,9,15,7,6,5,12,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step415481 : Forces 13 101 15 [1,3,0,9,0,7,6,5,12,14,8,2] [] Required := by
  refine splitGap ?_ step436959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436960⟩, True.intro⟩, step436961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371849 : Forces 13 101 14 [1,3,0,9,0,7,6,5,12,0,8,2] [] Required := by
  refine splitGap ?_ step415478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415479⟩, True.intro⟩, step415480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293605 : Forces 13 101 13 [1,3,0,9,0,7,6,5,12,0,8,2] [] Required := by
  refine advance 5 7 ?_ step371849
  decide +kernel

theorem step415482 : Forces 13 101 15 [1,3,0,9,0,7,6,5,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415483 : Forces 13 101 15 [1,3,14,9,0,7,6,5,0,12,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step436962 : Forces 13 101 16 [1,3,0,9,14,7,6,5,0,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436963 : Forces 13 101 16 [1,3,15,9,14,7,6,5,0,12,8,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step436964 : Forces 13 101 16 [1,3,0,9,14,7,6,5,15,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step415484 : Forces 13 101 15 [1,3,0,9,14,7,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step436962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436965 : Forces 13 101 16 [1,3,0,9,0,7,6,5,14,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436966 : Forces 13 101 16 [1,3,15,9,0,7,6,5,14,12,8,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step436967 : Forces 13 101 16 [1,3,0,9,15,7,6,5,14,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step415485 : Forces 13 101 15 [1,3,0,9,0,7,6,5,14,12,8,2] [] Required := by
  refine splitGap ?_ step436965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436966⟩, True.intro⟩, step436967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371850 : Forces 13 101 14 [1,3,0,9,0,7,6,5,0,12,8,2] [] Required := by
  refine splitGap ?_ step415482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415483⟩, True.intro⟩, step415484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293606 : Forces 13 101 13 [1,3,0,9,0,7,6,5,0,12,8,2] [] Required := by
  refine advance 5 7 ?_ step371850
  decide +kernel

theorem step202966 : Forces 13 101 12 [1,3,0,9,0,7,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293603⟩, True.intro⟩, step293604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293605⟩, step293606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128451 : Forces 13 101 11 [1,3,0,9,0,7,6,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202966
  decide +kernel

theorem step70700 : Forces 13 101 10 [1,3,0,9,0,7,6,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128451
  decide +kernel

theorem step70701 : Forces 13 101 10 [1,3,0,0,9,7,6,5,0,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e312614929344818840c2),(2,p 0x655252812938d1c318818c2),(3,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step70702 : Forces 13 101 10 [1,3,0,0,0,7,6,5,9,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step70703 : Forces 13 101 10 [1,3,0,0,0,7,6,5,0,9,8,2] [] Required := by
  refine priced 9999 [(476,p 0xc98940a49c4a4c44f24418820c2),(2381,p 0x264a503491c318818c2),(1905,p 0x162108),(2381,p 0x2108)] ?_
  decide +kernel

theorem step32957 : Forces 13 101 9 [1,3,0,0,0,7,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70699⟩, step70700⟩, step70701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70702⟩, step70703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14607 : Forces 13 101 8 [1,3,0,0,0,7,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32952⟩, step32953⟩, step32954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32955⟩, step32956⟩, step32957⟩, True.intro⟩
  decide +kernel

theorem step32958 : Forces 13 101 9 [1,3,0,0,0,0,6,5,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x659314918a41344f2c518828c2),(1,p 0x32c98a4913cd24418820c2),(1,p 0xc98a50f34b1c318818c2)] ?_
  decide +kernel

theorem step32959 : Forces 13 101 9 [1,3,8,0,0,0,6,5,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step70704 : Forces 13 101 10 [1,3,0,8,0,0,6,5,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70705 : Forces 13 101 10 [1,3,9,8,0,0,6,5,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step70706 : Forces 13 101 10 [1,3,0,8,9,0,6,5,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step70707 : Forces 13 101 10 [1,3,0,8,0,9,6,5,7,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70708 : Forces 13 101 10 [1,3,0,8,0,0,6,5,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step70709 : Forces 13 101 10 [1,3,0,8,0,0,6,5,7,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step32960 : Forces 13 101 9 [1,3,0,8,0,0,6,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step70704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70705⟩, True.intro⟩, step70706⟩, step70707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70708⟩, step70709⟩, True.intro⟩
  decide +kernel

theorem step32961 : Forces 13 101 9 [1,3,0,0,8,0,6,5,7,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step32962 : Forces 13 101 9 [1,3,0,0,0,8,6,5,7,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step32963 : Forces 13 101 9 [1,3,0,0,0,0,6,5,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step70710 : Forces 13 101 10 [1,3,0,0,0,0,6,5,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step70711 : Forces 13 101 10 [1,3,9,0,0,0,6,5,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step371851 : Forces 13 101 14 [1,3,0,9,0,0,6,5,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step371852 : Forces 13 101 14 [1,3,13,9,0,0,6,5,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step371853 : Forces 13 101 14 [1,3,0,9,13,0,6,5,7,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step415486 : Forces 13 101 15 [1,3,0,9,0,13,6,5,7,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415487 : Forces 13 101 15 [1,3,14,9,0,13,6,5,7,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step415488 : Forces 13 101 15 [1,3,0,9,14,13,6,5,7,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e2c518828c2)] ?_
  decide +kernel

theorem step415489 : Forces 13 101 15 [1,3,0,9,0,13,6,5,7,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step371854 : Forces 13 101 14 [1,3,0,9,0,13,6,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step415486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415487⟩, True.intro⟩, step415488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371855 : Forces 13 101 14 [1,3,0,9,0,0,6,5,7,13,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step293607 : Forces 13 101 13 [1,3,0,9,0,0,6,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step371851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371852⟩, True.intro⟩, step371853⟩, step371854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202967 : Forces 13 101 12 [1,3,0,9,0,0,6,5,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step293607
  decide +kernel

theorem step128452 : Forces 13 101 11 [1,3,0,9,0,0,6,5,7,0,8,2] [] Required := by
  refine advance 6 8 ?_ step202967
  decide +kernel

theorem step70712 : Forces 13 101 10 [1,3,0,9,0,0,6,5,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128452
  decide +kernel

theorem step70713 : Forces 13 101 10 [1,3,0,0,9,0,6,5,7,0,8,2] [] Required := by
  refine priced 25 [(2,p 0x19314918a40c51c992628f2c518828c2),(1,p 0x294a0c63091c318818c2),(4,p 0x18c61218c6)] ?_
  decide +kernel

theorem step70714 : Forces 13 101 10 [1,3,0,0,0,9,6,5,7,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step70715 : Forces 13 101 10 [1,3,0,0,0,0,6,5,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step32964 : Forces 13 101 9 [1,3,0,0,0,0,6,5,7,0,8,2] [] Required := by
  refine splitGap ?_ step70710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70711⟩, step70712⟩, step70713⟩, step70714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14608 : Forces 13 101 8 [1,3,0,0,0,0,6,5,7,0,0,2] [] Required := by
  refine splitGap ?_ step32958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32959⟩, step32960⟩, step32961⟩, step32962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32963⟩, step32964⟩, True.intro⟩
  decide +kernel

end Pure13L101
