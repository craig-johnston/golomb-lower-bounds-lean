import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32574 : Forces 13 101 9 [1,3,0,0,6,0,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step69663 : Forces 13 101 10 [1,3,8,0,6,0,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step69664 : Forces 13 101 10 [1,3,8,9,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step69665 : Forces 13 101 10 [1,3,8,0,6,9,5,0,0,7,0,2] [] Required := by
  refine priced 9999 [(714,p 0x3262d4655290712830841478c41852082902),(357,p 0xc98b51544841c2908),(1429,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step126874 : Forces 13 101 11 [1,3,8,0,6,0,5,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step126875 : Forces 13 101 11 [1,3,8,10,6,0,5,9,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step126876 : Forces 13 101 11 [1,3,8,0,6,10,5,9,0,7,0,2] [] Required := by
  refine priced 10004 [(313,p 0x19316a326250312714930a49488e41872083902),(520,p 0x64c5a8a94940949c68a41852082902),(2396,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step126877 : Forces 13 101 11 [1,3,8,0,6,0,5,9,10,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step126878 : Forces 13 101 11 [1,3,8,0,6,0,5,9,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69666 : Forces 13 101 10 [1,3,8,0,6,0,5,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step126874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126875⟩, True.intro⟩, step126876⟩, True.intro⟩, True.intro⟩, step126877⟩, True.intro⟩, step126878⟩, True.intro⟩
  decide +kernel

theorem step126879 : Forces 13 101 11 [1,3,8,0,6,0,5,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step126880 : Forces 13 101 11 [1,3,8,10,6,0,5,0,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126881 : Forces 13 101 11 [1,3,8,0,6,10,5,0,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step126882 : Forces 13 101 11 [1,3,8,0,6,0,5,10,9,7,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step126883 : Forces 13 101 11 [1,3,8,0,6,0,5,0,9,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69667 : Forces 13 101 10 [1,3,8,0,6,0,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step126879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126880⟩, True.intro⟩, step126881⟩, True.intro⟩, step126882⟩, True.intro⟩, True.intro⟩, step126883⟩, True.intro⟩
  decide +kernel

theorem step69668 : Forces 13 101 10 [1,3,8,0,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32575 : Forces 13 101 9 [1,3,8,0,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69664⟩, True.intro⟩, step69665⟩, True.intro⟩, step69666⟩, step69667⟩, True.intro⟩, step69668⟩, True.intro⟩
  decide +kernel

theorem step69669 : Forces 13 101 10 [1,3,0,8,6,0,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69670 : Forces 13 101 10 [1,3,9,8,6,0,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step69671 : Forces 13 101 10 [1,3,0,8,6,9,5,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step69672 : Forces 13 101 10 [1,3,0,8,6,0,5,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step126884 : Forces 13 101 11 [1,3,0,8,6,0,5,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126885 : Forces 13 101 11 [1,3,10,8,6,0,5,0,9,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step126886 : Forces 13 101 11 [1,3,0,8,6,10,5,0,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step126887 : Forces 13 101 11 [1,3,0,8,6,0,5,10,9,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201143 : Forces 13 101 12 [1,3,0,8,6,0,5,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201144 : Forces 13 101 12 [1,3,11,8,6,0,5,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step201145 : Forces 13 101 12 [1,3,0,8,6,11,5,0,9,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step201146 : Forces 13 101 12 [1,3,0,8,6,0,5,11,9,7,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126888 : Forces 13 101 11 [1,3,0,8,6,0,5,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step201143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201144⟩, True.intro⟩, True.intro⟩, step201145⟩, True.intro⟩, step201146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69673 : Forces 13 101 10 [1,3,0,8,6,0,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step126884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126885⟩, True.intro⟩, True.intro⟩, step126886⟩, True.intro⟩, step126887⟩, True.intro⟩, True.intro⟩, step126888⟩, True.intro⟩
  decide +kernel

theorem step126889 : Forces 13 101 11 [1,3,0,8,6,0,5,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126890 : Forces 13 101 11 [1,3,10,8,6,0,5,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step126891 : Forces 13 101 11 [1,3,0,8,6,10,5,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step291442 : Forces 13 101 13 [1,3,0,8,6,0,5,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291443 : Forces 13 101 13 [1,3,12,8,6,0,5,10,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step291444 : Forces 13 101 13 [1,3,0,8,6,12,5,10,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step291445 : Forces 13 101 13 [1,3,0,8,6,0,5,10,12,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step201147 : Forces 13 101 12 [1,3,0,8,6,0,5,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step291442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291443⟩, True.intro⟩, True.intro⟩, step291444⟩, True.intro⟩, True.intro⟩, step291445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126892 : Forces 13 101 11 [1,3,0,8,6,0,5,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step201147
  decide +kernel

theorem step291446 : Forces 13 101 13 [1,3,0,8,6,0,5,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291447 : Forces 13 101 13 [1,3,12,8,6,0,5,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step291448 : Forces 13 101 13 [1,3,0,8,6,12,5,0,10,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step291449 : Forces 13 101 13 [1,3,0,8,6,0,5,12,10,7,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step201148 : Forces 13 101 12 [1,3,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step291446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291447⟩, True.intro⟩, True.intro⟩, step291448⟩, True.intro⟩, step291449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126893 : Forces 13 101 11 [1,3,0,8,6,0,5,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step201148
  decide +kernel

theorem step69674 : Forces 13 101 10 [1,3,0,8,6,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step126889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126890⟩, True.intro⟩, True.intro⟩, step126891⟩, True.intro⟩, step126892⟩, step126893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32576 : Forces 13 101 9 [1,3,0,8,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69670⟩, True.intro⟩, True.intro⟩, step69671⟩, True.intro⟩, step69672⟩, step69673⟩, True.intro⟩, step69674⟩, True.intro⟩
  decide +kernel

theorem step69675 : Forces 13 101 10 [1,3,0,0,6,8,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step69676 : Forces 13 101 10 [1,3,9,0,6,8,5,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126894 : Forces 13 101 11 [1,3,0,9,6,8,5,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126895 : Forces 13 101 11 [1,3,10,9,6,8,5,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126896 : Forces 13 101 11 [1,3,0,9,6,8,5,10,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step201149 : Forces 13 101 12 [1,3,0,9,6,8,5,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step201150 : Forces 13 101 12 [1,3,11,9,6,8,5,0,10,7,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step201151 : Forces 13 101 12 [1,3,0,9,6,8,5,11,10,7,0,2] [] Required := by
  refine collision 3 7 7 10 28 ?_
  decide +kernel

theorem step201152 : Forces 13 101 12 [1,3,0,9,6,8,5,0,10,7,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step126897 : Forces 13 101 11 [1,3,0,9,6,8,5,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step201149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201151⟩, True.intro⟩, True.intro⟩, step201152⟩, True.intro⟩
  decide +kernel

theorem step126898 : Forces 13 101 11 [1,3,0,9,6,8,5,0,0,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step69677 : Forces 13 101 10 [1,3,0,9,6,8,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step126894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126896⟩, step126897⟩, True.intro⟩, step126898⟩, True.intro⟩
  decide +kernel

theorem step69678 : Forces 13 101 10 [1,3,0,0,6,8,5,9,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step126899 : Forces 13 101 11 [1,3,0,0,6,8,5,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step126900 : Forces 13 101 11 [1,3,10,0,6,8,5,0,9,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126901 : Forces 13 101 11 [1,3,0,10,6,8,5,0,9,7,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126902 : Forces 13 101 11 [1,3,0,0,6,8,5,10,9,7,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step126903 : Forces 13 101 11 [1,3,0,0,6,8,5,0,9,7,10,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step69679 : Forces 13 101 10 [1,3,0,0,6,8,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step126899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126900⟩, step126901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126902⟩, True.intro⟩, True.intro⟩, step126903⟩, True.intro⟩
  decide +kernel

theorem step69680 : Forces 13 101 10 [1,3,0,0,6,8,5,0,0,7,9,2] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step32577 : Forces 13 101 9 [1,3,0,0,6,8,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69676⟩, step69677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69678⟩, step69679⟩, True.intro⟩, step69680⟩, True.intro⟩
  decide +kernel

theorem step69681 : Forces 13 101 10 [1,3,0,0,6,0,5,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step69682 : Forces 13 101 10 [1,3,9,0,6,0,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step126904 : Forces 13 101 11 [1,3,0,9,6,0,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126905 : Forces 13 101 11 [1,3,10,9,6,0,5,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126906 : Forces 13 101 11 [1,3,0,9,6,10,5,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step126907 : Forces 13 101 11 [1,3,0,9,6,0,5,8,10,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step201153 : Forces 13 101 12 [1,3,0,9,6,0,5,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201154 : Forces 13 101 12 [1,3,11,9,6,0,5,8,0,7,10,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step201155 : Forces 13 101 12 [1,3,0,9,6,11,5,8,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step201156 : Forces 13 101 12 [1,3,0,9,6,0,5,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126908 : Forces 13 101 11 [1,3,0,9,6,0,5,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step201153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201154⟩, True.intro⟩, True.intro⟩, step201155⟩, True.intro⟩, True.intro⟩, step201156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69683 : Forces 13 101 10 [1,3,0,9,6,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step126904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126905⟩, True.intro⟩, True.intro⟩, step126906⟩, True.intro⟩, True.intro⟩, step126907⟩, True.intro⟩, step126908⟩, True.intro⟩
  decide +kernel

theorem step126909 : Forces 13 101 11 [1,3,0,0,6,9,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step126910 : Forces 13 101 11 [1,3,10,0,6,9,5,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126911 : Forces 13 101 11 [1,3,0,10,6,9,5,8,0,7,0,2] [] Required := by
  refine priced 10006 [(556,p 0xc98b519312818938a498524a3c718838c2),(555,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step126912 : Forces 13 101 11 [1,3,0,0,6,9,5,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step126913 : Forces 13 101 11 [1,3,0,0,6,9,5,8,0,7,10,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step69684 : Forces 13 101 10 [1,3,0,0,6,9,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step126909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126910⟩, step126911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126912⟩, True.intro⟩, step126913⟩, True.intro⟩
  decide +kernel

theorem step69685 : Forces 13 101 10 [1,3,0,0,6,0,5,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step126914 : Forces 13 101 11 [1,3,0,0,6,0,5,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step126915 : Forces 13 101 11 [1,3,10,0,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126916 : Forces 13 101 11 [1,3,0,10,6,0,5,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step126917 : Forces 13 101 11 [1,3,0,0,6,10,5,8,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step126918 : Forces 13 101 11 [1,3,0,0,6,0,5,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step69686 : Forces 13 101 10 [1,3,0,0,6,0,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step126914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126915⟩, step126916⟩, True.intro⟩, step126917⟩, True.intro⟩, True.intro⟩, step126918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32578 : Forces 13 101 9 [1,3,0,0,6,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step69681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69682⟩, step69683⟩, True.intro⟩, step69684⟩, True.intro⟩, True.intro⟩, step69685⟩, True.intro⟩, step69686⟩, True.intro⟩
  decide +kernel

theorem step69687 : Forces 13 101 10 [1,3,0,0,6,0,5,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step126919 : Forces 13 101 11 [1,3,9,0,6,0,5,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step126920 : Forces 13 101 11 [1,3,9,10,6,0,5,0,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step126921 : Forces 13 101 11 [1,3,9,0,6,10,5,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126922 : Forces 13 101 11 [1,3,9,0,6,0,5,10,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step126923 : Forces 13 101 11 [1,3,9,0,6,0,5,0,8,7,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step69688 : Forces 13 101 10 [1,3,9,0,6,0,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step126919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126920⟩, True.intro⟩, step126921⟩, True.intro⟩, step126922⟩, True.intro⟩, True.intro⟩, step126923⟩, True.intro⟩
  decide +kernel

theorem step69689 : Forces 13 101 10 [1,3,0,9,6,0,5,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step69690 : Forces 13 101 10 [1,3,0,0,6,9,5,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step69691 : Forces 13 101 10 [1,3,0,0,6,0,5,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step126924 : Forces 13 101 11 [1,3,0,0,6,0,5,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step126925 : Forces 13 101 11 [1,3,10,0,6,0,5,0,8,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x990838f1cc5162106)] ?_
  decide +kernel

theorem step126926 : Forces 13 101 11 [1,3,0,10,6,0,5,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step126927 : Forces 13 101 11 [1,3,0,0,6,10,5,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step126928 : Forces 13 101 11 [1,3,0,0,6,0,5,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step69692 : Forces 13 101 10 [1,3,0,0,6,0,5,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step126924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126925⟩, step126926⟩, True.intro⟩, step126927⟩, True.intro⟩, step126928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32579 : Forces 13 101 9 [1,3,0,0,6,0,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step69687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69688⟩, step69689⟩, True.intro⟩, step69690⟩, True.intro⟩, step69691⟩, True.intro⟩, True.intro⟩, step69692⟩, True.intro⟩
  decide +kernel

theorem step69693 : Forces 13 101 10 [1,3,0,0,6,0,5,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201157 : Forces 13 101 12 [1,3,9,0,6,0,5,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step201158 : Forces 13 101 12 [1,3,9,11,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step201159 : Forces 13 101 12 [1,3,9,0,6,11,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step201160 : Forces 13 101 12 [1,3,9,0,6,0,5,11,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step201161 : Forces 13 101 12 [1,3,9,0,6,0,5,0,11,7,8,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e3c731458a41852082902),(2106,p 0x22420e3c63142908),(1579,p 0x89083863182108)] ?_
  decide +kernel

theorem step126929 : Forces 13 101 11 [1,3,9,0,6,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step201157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201158⟩, True.intro⟩, step201159⟩, True.intro⟩, step201160⟩, step201161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69694 : Forces 13 101 10 [1,3,9,0,6,0,5,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126929
  decide +kernel

theorem step69695 : Forces 13 101 10 [1,3,0,9,6,0,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step69696 : Forces 13 101 10 [1,3,0,0,6,9,5,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step201162 : Forces 13 101 12 [1,3,0,0,6,0,5,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step201163 : Forces 13 101 12 [1,3,11,0,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step201164 : Forces 13 101 12 [1,3,0,11,6,0,5,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step201165 : Forces 13 101 12 [1,3,0,0,6,11,5,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step201166 : Forces 13 101 12 [1,3,0,0,6,0,5,9,11,7,8,2] [] Required := by
  refine priced 10000 [(476,p 0x990628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step126930 : Forces 13 101 11 [1,3,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step201162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201163⟩, step201164⟩, True.intro⟩, step201165⟩, True.intro⟩, True.intro⟩, step201166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69697 : Forces 13 101 10 [1,3,0,0,6,0,5,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126930
  decide +kernel

theorem step201167 : Forces 13 101 12 [1,3,0,0,6,0,5,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201168 : Forces 13 101 12 [1,3,11,0,6,0,5,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step201169 : Forces 13 101 12 [1,3,0,11,6,0,5,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step201170 : Forces 13 101 12 [1,3,0,0,6,11,5,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step201171 : Forces 13 101 12 [1,3,0,0,6,0,5,11,9,7,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126931 : Forces 13 101 11 [1,3,0,0,6,0,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step201167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201168⟩, step201169⟩, True.intro⟩, step201170⟩, True.intro⟩, step201171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69698 : Forces 13 101 10 [1,3,0,0,6,0,5,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126931
  decide +kernel

theorem step32580 : Forces 13 101 9 [1,3,0,0,6,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step69693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69694⟩, step69695⟩, True.intro⟩, step69696⟩, True.intro⟩, step69697⟩, step69698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14529 : Forces 13 101 8 [1,3,0,0,6,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32575⟩, step32576⟩, True.intro⟩, step32577⟩, True.intro⟩, step32578⟩, step32579⟩, True.intro⟩, step32580⟩, True.intro⟩
  decide +kernel

theorem step32581 : Forces 13 101 9 [1,3,0,0,6,0,5,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step126932 : Forces 13 101 11 [1,3,8,0,6,0,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step126933 : Forces 13 101 11 [1,3,8,10,6,0,5,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step126934 : Forces 13 101 11 [1,3,8,0,6,10,5,0,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x154c84202908),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step126935 : Forces 13 101 11 [1,3,8,0,6,0,5,10,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step370326 : Forces 13 101 14 [1,3,8,0,6,0,5,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step370327 : Forces 13 101 14 [1,3,8,13,6,0,5,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step414772 : Forces 13 101 15 [1,3,8,0,6,13,5,0,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step414773 : Forces 13 101 15 [1,3,8,14,6,13,5,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x3262924c941c420c),(1,p 0x3252924c941c420c)] ?_
  decide +kernel

theorem step414774 : Forces 13 101 15 [1,3,8,0,6,13,5,14,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step414775 : Forces 13 101 15 [1,3,8,0,6,13,5,0,10,14,7,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step370328 : Forces 13 101 14 [1,3,8,0,6,13,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step414772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414774⟩, True.intro⟩, step414775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414776 : Forces 13 101 15 [1,3,8,0,6,0,5,13,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step414777 : Forces 13 101 15 [1,3,8,14,6,0,5,13,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step436637 : Forces 13 101 16 [1,3,8,0,6,14,5,13,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436638 : Forces 13 101 16 [1,3,8,15,6,14,5,13,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step436639 : Forces 13 101 16 [1,3,8,0,6,14,5,13,10,15,7,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step414778 : Forces 13 101 15 [1,3,8,0,6,14,5,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step436637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414779 : Forces 13 101 15 [1,3,8,0,6,0,5,13,10,14,7,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step370329 : Forces 13 101 14 [1,3,8,0,6,0,5,13,10,0,7,2] [] Required := by
  refine splitGap ?_ step414776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414777⟩, True.intro⟩, step414778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414780 : Forces 13 101 15 [1,3,8,0,6,0,5,0,10,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step414781 : Forces 13 101 15 [1,3,8,14,6,0,5,0,10,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step414782 : Forces 13 101 15 [1,3,8,0,6,14,5,0,10,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step436640 : Forces 13 101 16 [1,3,8,0,6,0,5,14,10,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436641 : Forces 13 101 16 [1,3,8,15,6,0,5,14,10,13,7,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step436642 : Forces 13 101 16 [1,3,8,0,6,15,5,14,10,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step414783 : Forces 13 101 15 [1,3,8,0,6,0,5,14,10,13,7,2] [] Required := by
  refine splitGap ?_ step436640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436641⟩, True.intro⟩, step436642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370330 : Forces 13 101 14 [1,3,8,0,6,0,5,0,10,13,7,2] [] Required := by
  refine splitGap ?_ step414780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414781⟩, True.intro⟩, step414782⟩, True.intro⟩, step414783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291450 : Forces 13 101 13 [1,3,8,0,6,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step370326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370327⟩, True.intro⟩, step370328⟩, True.intro⟩, step370329⟩, True.intro⟩, step370330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201172 : Forces 13 101 12 [1,3,8,0,6,0,5,0,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step291450
  decide +kernel

theorem step126936 : Forces 13 101 11 [1,3,8,0,6,0,5,0,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step201172
  decide +kernel

theorem step370331 : Forces 13 101 14 [1,3,8,0,6,0,5,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step370332 : Forces 13 101 14 [1,3,8,13,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step370333 : Forces 13 101 14 [1,3,8,0,6,13,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step414784 : Forces 13 101 15 [1,3,8,0,6,0,5,13,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step414785 : Forces 13 101 15 [1,3,8,14,6,0,5,13,0,10,7,2] [] Required := by
  refine priced 3 [(1,p 0x25291e318a)] ?_
  decide +kernel

theorem step414786 : Forces 13 101 15 [1,3,8,0,6,14,5,13,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step436643 : Forces 13 101 16 [1,3,8,0,6,0,5,13,14,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step436644 : Forces 13 101 16 [1,3,8,15,6,0,5,13,14,10,7,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step436645 : Forces 13 101 16 [1,3,8,0,6,15,5,13,14,10,7,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step414787 : Forces 13 101 15 [1,3,8,0,6,0,5,13,14,10,7,2] [] Required := by
  refine splitGap ?_ step436643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436644⟩, True.intro⟩, step436645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370334 : Forces 13 101 14 [1,3,8,0,6,0,5,13,0,10,7,2] [] Required := by
  refine splitGap ?_ step414784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414785⟩, True.intro⟩, step414786⟩, True.intro⟩, True.intro⟩, step414787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414788 : Forces 13 101 15 [1,3,8,0,6,0,5,0,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step414789 : Forces 13 101 15 [1,3,8,14,6,0,5,0,13,10,7,2] [] Required := by
  refine collision 0 5 8 12 32 ?_
  decide +kernel

theorem step414790 : Forces 13 101 15 [1,3,8,0,6,14,5,0,13,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step414791 : Forces 13 101 15 [1,3,8,0,6,0,5,14,13,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step370335 : Forces 13 101 14 [1,3,8,0,6,0,5,0,13,10,7,2] [] Required := by
  refine splitGap ?_ step414788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414789⟩, True.intro⟩, step414790⟩, True.intro⟩, step414791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291451 : Forces 13 101 13 [1,3,8,0,6,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step370331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step370332⟩, True.intro⟩, step370333⟩, True.intro⟩, step370334⟩, step370335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201173 : Forces 13 101 12 [1,3,8,0,6,0,5,0,0,10,7,2] [] Required := by
  refine advance 0 3 ?_ step291451
  decide +kernel

theorem step126937 : Forces 13 101 11 [1,3,8,0,6,0,5,0,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step201173
  decide +kernel

theorem step69699 : Forces 13 101 10 [1,3,8,0,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step126932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126933⟩, True.intro⟩, step126934⟩, True.intro⟩, step126935⟩, step126936⟩, step126937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32582 : Forces 13 101 9 [1,3,8,0,6,0,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69699
  decide +kernel

theorem step126938 : Forces 13 101 11 [1,3,0,8,6,0,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126939 : Forces 13 101 11 [1,3,10,8,6,0,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step201174 : Forces 13 101 12 [1,3,0,8,6,10,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201175 : Forces 13 101 12 [1,3,11,8,6,10,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step201176 : Forces 13 101 12 [1,3,0,8,6,10,5,11,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step291452 : Forces 13 101 13 [1,3,0,8,6,10,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291453 : Forces 13 101 13 [1,3,12,8,6,10,5,0,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step370336 : Forces 13 101 14 [1,3,0,8,6,10,5,12,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step370337 : Forces 13 101 14 [1,3,13,8,6,10,5,12,11,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370338 : Forces 13 101 14 [1,3,0,8,6,10,5,12,11,13,7,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step291454 : Forces 13 101 13 [1,3,0,8,6,10,5,12,11,0,7,2] [] Required := by
  refine splitGap ?_ step370336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291455 : Forces 13 101 13 [1,3,0,8,6,10,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step201177 : Forces 13 101 12 [1,3,0,8,6,10,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step291452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291454⟩, True.intro⟩, step291455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291456 : Forces 13 101 13 [1,3,0,8,6,10,5,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step291457 : Forces 13 101 13 [1,3,12,8,6,10,5,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step370339 : Forces 13 101 14 [1,3,0,8,6,10,5,12,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370340 : Forces 13 101 14 [1,3,13,8,6,10,5,12,0,11,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step370341 : Forces 13 101 14 [1,3,0,8,6,10,5,12,13,11,7,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step291458 : Forces 13 101 13 [1,3,0,8,6,10,5,12,0,11,7,2] [] Required := by
  refine splitGap ?_ step370339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370342 : Forces 13 101 14 [1,3,0,8,6,10,5,0,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step370343 : Forces 13 101 14 [1,3,13,8,6,10,5,0,12,11,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step370344 : Forces 13 101 14 [1,3,0,8,6,10,5,13,12,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step291459 : Forces 13 101 13 [1,3,0,8,6,10,5,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step370342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201178 : Forces 13 101 12 [1,3,0,8,6,10,5,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step291456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291458⟩, step291459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126940 : Forces 13 101 11 [1,3,0,8,6,10,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step201174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201176⟩, step201177⟩, step201178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201179 : Forces 13 101 12 [1,3,0,8,6,0,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201180 : Forces 13 101 12 [1,3,11,8,6,0,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step291460 : Forces 13 101 13 [1,3,0,8,6,11,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291461 : Forces 13 101 13 [1,3,12,8,6,11,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step291462 : Forces 13 101 13 [1,3,0,8,6,11,5,10,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step370345 : Forces 13 101 14 [1,3,0,8,6,11,5,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370346 : Forces 13 101 14 [1,3,13,8,6,11,5,10,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step370347 : Forces 13 101 14 [1,3,0,8,6,11,5,10,13,12,7,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step291463 : Forces 13 101 13 [1,3,0,8,6,11,5,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step370345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201181 : Forces 13 101 12 [1,3,0,8,6,11,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step291460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291462⟩, step291463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291464 : Forces 13 101 13 [1,3,0,8,6,0,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291465 : Forces 13 101 13 [1,3,12,8,6,0,5,10,11,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step291466 : Forces 13 101 13 [1,3,0,8,6,12,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291467 : Forces 13 101 13 [1,3,0,8,6,0,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step201182 : Forces 13 101 12 [1,3,0,8,6,0,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step291464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291465⟩, True.intro⟩, True.intro⟩, step291466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291468 : Forces 13 101 13 [1,3,0,8,6,0,5,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291469 : Forces 13 101 13 [1,3,12,8,6,0,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step291470 : Forces 13 101 13 [1,3,0,8,6,12,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step370348 : Forces 13 101 14 [1,3,0,8,6,0,5,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370349 : Forces 13 101 14 [1,3,13,8,6,0,5,10,12,11,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step370350 : Forces 13 101 14 [1,3,0,8,6,13,5,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step291471 : Forces 13 101 13 [1,3,0,8,6,0,5,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step370348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370349⟩, True.intro⟩, True.intro⟩, step370350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201183 : Forces 13 101 12 [1,3,0,8,6,0,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step291468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291469⟩, True.intro⟩, True.intro⟩, step291470⟩, True.intro⟩, True.intro⟩, step291471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126941 : Forces 13 101 11 [1,3,0,8,6,0,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step201179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201180⟩, True.intro⟩, True.intro⟩, step201181⟩, True.intro⟩, True.intro⟩, step201182⟩, step201183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201184 : Forces 13 101 12 [1,3,0,8,6,0,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201185 : Forces 13 101 12 [1,3,11,8,6,0,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step291472 : Forces 13 101 13 [1,3,0,8,6,11,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291473 : Forces 13 101 13 [1,3,12,8,6,11,5,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step291474 : Forces 13 101 13 [1,3,0,8,6,11,5,12,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step291475 : Forces 13 101 13 [1,3,0,8,6,11,5,0,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step201186 : Forces 13 101 12 [1,3,0,8,6,11,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step291472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291474⟩, True.intro⟩, step291475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291476 : Forces 13 101 13 [1,3,0,8,6,0,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291477 : Forces 13 101 13 [1,3,12,8,6,0,5,11,10,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step291478 : Forces 13 101 13 [1,3,0,8,6,12,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291479 : Forces 13 101 13 [1,3,0,8,6,0,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step201187 : Forces 13 101 12 [1,3,0,8,6,0,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step291476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291477⟩, True.intro⟩, True.intro⟩, step291478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291480 : Forces 13 101 13 [1,3,0,8,6,0,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291481 : Forces 13 101 13 [1,3,12,8,6,0,5,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step291482 : Forces 13 101 13 [1,3,0,8,6,12,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step370351 : Forces 13 101 14 [1,3,0,8,6,0,5,12,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370352 : Forces 13 101 14 [1,3,13,8,6,0,5,12,10,11,7,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step370353 : Forces 13 101 14 [1,3,0,8,6,13,5,12,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step291483 : Forces 13 101 13 [1,3,0,8,6,0,5,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step370351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370352⟩, True.intro⟩, True.intro⟩, step370353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201188 : Forces 13 101 12 [1,3,0,8,6,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step291480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291481⟩, True.intro⟩, True.intro⟩, step291482⟩, True.intro⟩, step291483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126942 : Forces 13 101 11 [1,3,0,8,6,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step201184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201185⟩, True.intro⟩, True.intro⟩, step201186⟩, True.intro⟩, step201187⟩, True.intro⟩, step201188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201189 : Forces 13 101 12 [1,3,0,8,6,0,5,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201190 : Forces 13 101 12 [1,3,11,8,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step201191 : Forces 13 101 12 [1,3,0,8,6,11,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step291484 : Forces 13 101 13 [1,3,0,8,6,0,5,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291485 : Forces 13 101 13 [1,3,12,8,6,0,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291486 : Forces 13 101 13 [1,3,0,8,6,12,5,11,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step370354 : Forces 13 101 14 [1,3,0,8,6,0,5,11,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step370355 : Forces 13 101 14 [1,3,13,8,6,0,5,11,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step370356 : Forces 13 101 14 [1,3,0,8,6,13,5,11,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step291487 : Forces 13 101 13 [1,3,0,8,6,0,5,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step370354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370355⟩, True.intro⟩, True.intro⟩, step370356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201192 : Forces 13 101 12 [1,3,0,8,6,0,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step291484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291485⟩, True.intro⟩, True.intro⟩, step291486⟩, True.intro⟩, True.intro⟩, step291487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291488 : Forces 13 101 13 [1,3,0,8,6,0,5,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291489 : Forces 13 101 13 [1,3,12,8,6,0,5,0,11,10,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step291490 : Forces 13 101 13 [1,3,0,8,6,12,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291491 : Forces 13 101 13 [1,3,0,8,6,0,5,12,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201193 : Forces 13 101 12 [1,3,0,8,6,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step291488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291489⟩, True.intro⟩, True.intro⟩, step291490⟩, True.intro⟩, step291491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126943 : Forces 13 101 11 [1,3,0,8,6,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step201189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201190⟩, True.intro⟩, True.intro⟩, step201191⟩, True.intro⟩, step201192⟩, step201193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69700 : Forces 13 101 10 [1,3,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step126938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126939⟩, True.intro⟩, True.intro⟩, step126940⟩, True.intro⟩, step126941⟩, step126942⟩, step126943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32583 : Forces 13 101 9 [1,3,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69700
  decide +kernel

end Pure13L101
