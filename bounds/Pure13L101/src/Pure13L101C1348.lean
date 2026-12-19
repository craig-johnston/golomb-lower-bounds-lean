import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step141945 : Forces 13 101 11 [1,4,0,0,6,0,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313074 : Forces 13 101 13 [1,4,10,0,6,0,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383744 : Forces 13 101 14 [1,4,10,12,6,0,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383745 : Forces 13 101 14 [1,4,10,12,6,13,8,3,0,0,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step383746 : Forces 13 101 14 [1,4,10,12,6,0,8,3,13,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step383747 : Forces 13 101 14 [1,4,10,12,6,0,8,3,0,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step313075 : Forces 13 101 13 [1,4,10,12,6,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step383744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383745⟩, True.intro⟩, True.intro⟩, step383746⟩, step383747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383748 : Forces 13 101 14 [1,4,10,0,6,12,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step383749 : Forces 13 101 14 [1,4,10,13,6,12,8,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step383750 : Forces 13 101 14 [1,4,10,0,6,12,8,3,13,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step383751 : Forces 13 101 14 [1,4,10,0,6,12,8,3,0,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step313076 : Forces 13 101 13 [1,4,10,0,6,12,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step383748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383750⟩, step383751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313077 : Forces 13 101 13 [1,4,10,0,6,0,8,3,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step383752 : Forces 13 101 14 [1,4,10,0,6,0,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383753 : Forces 13 101 14 [1,4,10,13,6,0,8,3,0,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step383754 : Forces 13 101 14 [1,4,10,0,6,13,8,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step383755 : Forces 13 101 14 [1,4,10,0,6,0,8,3,13,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step313078 : Forces 13 101 13 [1,4,10,0,6,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step383752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383753⟩, True.intro⟩, step383754⟩, True.intro⟩, True.intro⟩, step383755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219868 : Forces 13 101 12 [1,4,10,0,6,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313075⟩, True.intro⟩, step313076⟩, True.intro⟩, True.intro⟩, step313077⟩, step313078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141946 : Forces 13 101 11 [1,4,10,0,6,0,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219868
  decide +kernel

theorem step313079 : Forces 13 101 13 [1,4,0,10,6,0,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313080 : Forces 13 101 13 [1,4,12,10,6,0,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step383756 : Forces 13 101 14 [1,4,0,10,6,12,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383757 : Forces 13 101 14 [1,4,13,10,6,12,8,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step383758 : Forces 13 101 14 [1,4,0,10,6,12,8,3,13,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step383759 : Forces 13 101 14 [1,4,0,10,6,12,8,3,0,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step313081 : Forces 13 101 13 [1,4,0,10,6,12,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step383756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383758⟩, step383759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383760 : Forces 13 101 14 [1,4,0,10,6,0,8,3,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383761 : Forces 13 101 14 [1,4,13,10,6,0,8,3,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step383762 : Forces 13 101 14 [1,4,0,10,6,13,8,3,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step383763 : Forces 13 101 14 [1,4,0,10,6,0,8,3,12,13,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step313082 : Forces 13 101 13 [1,4,0,10,6,0,8,3,12,0,7,2] [] Required := by
  refine splitGap ?_ step383760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383761⟩, True.intro⟩, True.intro⟩, step383762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383764 : Forces 13 101 14 [1,4,0,10,6,0,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step421858 : Forces 13 101 15 [1,4,13,10,6,0,8,3,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421859 : Forces 13 101 15 [1,4,13,10,6,14,8,3,0,12,7,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step421860 : Forces 13 101 15 [1,4,13,10,6,0,8,3,14,12,7,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step383765 : Forces 13 101 14 [1,4,13,10,6,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step421858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421859⟩, True.intro⟩, True.intro⟩, step421860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383766 : Forces 13 101 14 [1,4,0,10,6,13,8,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step383767 : Forces 13 101 14 [1,4,0,10,6,0,8,3,13,12,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step313083 : Forces 13 101 13 [1,4,0,10,6,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step383764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383765⟩, True.intro⟩, True.intro⟩, step383766⟩, True.intro⟩, True.intro⟩, step383767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219869 : Forces 13 101 12 [1,4,0,10,6,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313080⟩, True.intro⟩, True.intro⟩, step313081⟩, True.intro⟩, True.intro⟩, step313082⟩, step313083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141947 : Forces 13 101 11 [1,4,0,10,6,0,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219869
  decide +kernel

theorem step313084 : Forces 13 101 13 [1,4,0,0,6,10,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step313085 : Forces 13 101 13 [1,4,12,0,6,10,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step313086 : Forces 13 101 13 [1,4,0,12,6,10,8,3,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step383768 : Forces 13 101 14 [1,4,0,0,6,10,8,3,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step383769 : Forces 13 101 14 [1,4,13,0,6,10,8,3,12,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step383770 : Forces 13 101 14 [1,4,0,13,6,10,8,3,12,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step383771 : Forces 13 101 14 [1,4,0,0,6,10,8,3,12,13,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step313087 : Forces 13 101 13 [1,4,0,0,6,10,8,3,12,0,7,2] [] Required := by
  refine splitGap ?_ step383768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383769⟩, step383770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313088 : Forces 13 101 13 [1,4,0,0,6,10,8,3,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step219870 : Forces 13 101 12 [1,4,0,0,6,10,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step313084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313085⟩, step313086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313087⟩, step313088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141948 : Forces 13 101 11 [1,4,0,0,6,10,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219870
  decide +kernel

theorem step313089 : Forces 13 101 13 [1,4,0,0,6,0,8,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step421861 : Forces 13 101 15 [1,4,12,0,6,0,8,3,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step440093 : Forces 13 101 16 [1,4,12,14,6,0,8,3,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step440094 : Forces 13 101 16 [1,4,12,14,6,15,8,3,10,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step440095 : Forces 13 101 16 [1,4,12,14,6,0,8,3,10,15,7,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step421862 : Forces 13 101 15 [1,4,12,14,6,0,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step440093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440096 : Forces 13 101 16 [1,4,12,0,6,14,8,3,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440097 : Forces 13 101 16 [1,4,12,15,6,14,8,3,10,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step440098 : Forces 13 101 16 [1,4,12,0,6,14,8,3,10,15,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step421863 : Forces 13 101 15 [1,4,12,0,6,14,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step440096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421864 : Forces 13 101 15 [1,4,12,0,6,0,8,3,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step383772 : Forces 13 101 14 [1,4,12,0,6,0,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step421861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421862⟩, True.intro⟩, step421863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313090 : Forces 13 101 13 [1,4,12,0,6,0,8,3,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step383772
  decide +kernel

theorem step313091 : Forces 13 101 13 [1,4,0,12,6,0,8,3,10,0,7,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step313092 : Forces 13 101 13 [1,4,0,0,6,12,8,3,10,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290314714a3112c518828c2),(2,p 0x326292314814a3912c518828c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step313093 : Forces 13 101 13 [1,4,0,0,6,0,8,3,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step219871 : Forces 13 101 12 [1,4,0,0,6,0,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step313089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313090⟩, step313091⟩, True.intro⟩, step313092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141949 : Forces 13 101 11 [1,4,0,0,6,0,8,3,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219871
  decide +kernel

theorem step313094 : Forces 13 101 13 [1,4,0,0,6,0,8,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313095 : Forces 13 101 13 [1,4,12,0,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step383773 : Forces 13 101 14 [1,4,0,12,6,0,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383774 : Forces 13 101 14 [1,4,13,12,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step383775 : Forces 13 101 14 [1,4,0,12,6,13,8,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step383776 : Forces 13 101 14 [1,4,0,12,6,0,8,3,13,10,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step313096 : Forces 13 101 13 [1,4,0,12,6,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step383773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383774⟩, True.intro⟩, True.intro⟩, step383775⟩, True.intro⟩, True.intro⟩, step383776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383777 : Forces 13 101 14 [1,4,0,0,6,12,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step383778 : Forces 13 101 14 [1,4,13,0,6,12,8,3,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step383779 : Forces 13 101 14 [1,4,0,13,6,12,8,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step383780 : Forces 13 101 14 [1,4,0,0,6,12,8,3,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step313097 : Forces 13 101 13 [1,4,0,0,6,12,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step383777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383778⟩, step383779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313098 : Forces 13 101 13 [1,4,0,0,6,0,8,3,12,10,7,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step219872 : Forces 13 101 12 [1,4,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step313094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313095⟩, step313096⟩, True.intro⟩, step313097⟩, True.intro⟩, True.intro⟩, step313098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141950 : Forces 13 101 11 [1,4,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step219872
  decide +kernel

theorem step81314 : Forces 13 101 10 [1,4,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141946⟩, step141947⟩, True.intro⟩, step141948⟩, True.intro⟩, True.intro⟩, step141949⟩, step141950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38810 : Forces 13 101 9 [1,4,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81314
  decide +kernel

theorem step141951 : Forces 13 101 11 [1,4,0,0,6,0,0,3,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step313099 : Forces 13 101 13 [1,4,10,0,6,0,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step313100 : Forces 13 101 13 [1,4,10,12,6,0,0,3,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482699062863103186),(1,p 0x294a22318c)] ?_
  decide +kernel

theorem step383781 : Forces 13 101 14 [1,4,10,0,6,12,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step383782 : Forces 13 101 14 [1,4,10,13,6,12,0,3,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step383783 : Forces 13 101 14 [1,4,10,0,6,12,13,3,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step383784 : Forces 13 101 14 [1,4,10,0,6,12,0,3,8,13,7,2] [] Required := by
  refine priced 9 [(1,p 0xa92730839468a41852082902)] ?_
  decide +kernel

theorem step313101 : Forces 13 101 13 [1,4,10,0,6,12,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383782⟩, True.intro⟩, True.intro⟩, step383783⟩, True.intro⟩, True.intro⟩, step383784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313102 : Forces 13 101 13 [1,4,10,0,6,0,12,3,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step313103 : Forces 13 101 13 [1,4,10,0,6,0,0,3,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c831468a41852082902)] ?_
  decide +kernel

theorem step219873 : Forces 13 101 12 [1,4,10,0,6,0,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step313099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313100⟩, True.intro⟩, step313101⟩, step313102⟩, True.intro⟩, True.intro⟩, step313103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141952 : Forces 13 101 11 [1,4,10,0,6,0,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219873
  decide +kernel

theorem step141953 : Forces 13 101 11 [1,4,0,10,6,0,0,3,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c9314398834518828c2),(527,p 0x19314918a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step313104 : Forces 13 101 13 [1,4,0,0,6,10,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step313105 : Forces 13 101 13 [1,4,12,0,6,10,0,3,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step383785 : Forces 13 101 14 [1,4,0,12,6,10,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step383786 : Forces 13 101 14 [1,4,13,12,6,10,0,3,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step383787 : Forces 13 101 14 [1,4,0,12,6,10,13,3,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step383788 : Forces 13 101 14 [1,4,0,12,6,10,0,3,8,13,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step313106 : Forces 13 101 13 [1,4,0,12,6,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383787⟩, True.intro⟩, True.intro⟩, step383788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383789 : Forces 13 101 14 [1,4,0,0,6,10,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step421865 : Forces 13 101 15 [1,4,13,0,6,10,12,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step421866 : Forces 13 101 15 [1,4,13,14,6,10,12,3,8,0,7,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step421867 : Forces 13 101 15 [1,4,13,0,6,10,12,3,8,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step383790 : Forces 13 101 14 [1,4,13,0,6,10,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step421865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383791 : Forces 13 101 14 [1,4,0,13,6,10,12,3,8,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step383792 : Forces 13 101 14 [1,4,0,0,6,10,12,3,8,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step313107 : Forces 13 101 13 [1,4,0,0,6,10,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383790⟩, step383791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313108 : Forces 13 101 13 [1,4,0,0,6,10,0,3,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step219874 : Forces 13 101 12 [1,4,0,0,6,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step313104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313105⟩, step313106⟩, True.intro⟩, True.intro⟩, step313107⟩, True.intro⟩, True.intro⟩, step313108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141954 : Forces 13 101 11 [1,4,0,0,6,10,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219874
  decide +kernel

theorem step141955 : Forces 13 101 11 [1,4,0,0,6,0,10,3,8,0,7,2] [] Required := by
  refine priced 50 [(1,p 0x19314918a40a51c992629134518828c2),(4,p 0x19314918a40a51c992628d2c518828c2),(2,p 0x18c61218c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step141956 : Forces 13 101 11 [1,4,0,0,6,0,0,3,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step81315 : Forces 13 101 10 [1,4,0,0,6,0,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step141951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141952⟩, step141953⟩, True.intro⟩, step141954⟩, step141955⟩, True.intro⟩, True.intro⟩, step141956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38811 : Forces 13 101 9 [1,4,0,0,6,0,0,3,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81315
  decide +kernel

theorem step141957 : Forces 13 101 11 [1,4,0,0,6,0,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step141958 : Forces 13 101 11 [1,4,10,0,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step219875 : Forces 13 101 12 [1,4,0,10,6,0,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step219876 : Forces 13 101 12 [1,4,11,10,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step219877 : Forces 13 101 12 [1,4,0,10,6,11,0,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step313109 : Forces 13 101 13 [1,4,0,10,6,0,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313110 : Forces 13 101 13 [1,4,12,10,6,0,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383793 : Forces 13 101 14 [1,4,0,10,6,12,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383794 : Forces 13 101 14 [1,4,13,10,6,12,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step383795 : Forces 13 101 14 [1,4,0,10,6,12,11,3,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step313111 : Forces 13 101 13 [1,4,0,10,6,12,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step383793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313112 : Forces 13 101 13 [1,4,0,10,6,0,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219878 : Forces 13 101 12 [1,4,0,10,6,0,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step313109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313110⟩, True.intro⟩, True.intro⟩, step313111⟩, True.intro⟩, True.intro⟩, step313112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219879 : Forces 13 101 12 [1,4,0,10,6,0,0,3,11,8,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x1544831431882c518828c2),(556,p 0x89a318a)] ?_
  decide +kernel

theorem step141959 : Forces 13 101 11 [1,4,0,10,6,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219876⟩, True.intro⟩, True.intro⟩, step219877⟩, step219878⟩, True.intro⟩, step219879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219880 : Forces 13 101 12 [1,4,0,0,6,10,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step219881 : Forces 13 101 12 [1,4,11,0,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step219882 : Forces 13 101 12 [1,4,0,11,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step313113 : Forces 13 101 13 [1,4,0,0,6,10,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313114 : Forces 13 101 13 [1,4,12,0,6,10,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383796 : Forces 13 101 14 [1,4,0,12,6,10,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383797 : Forces 13 101 14 [1,4,13,12,6,10,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step383798 : Forces 13 101 14 [1,4,0,12,6,10,11,3,13,8,7,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step313115 : Forces 13 101 13 [1,4,0,12,6,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step383796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313116 : Forces 13 101 13 [1,4,0,0,6,10,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219883 : Forces 13 101 12 [1,4,0,0,6,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step313113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313114⟩, step313115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219884 : Forces 13 101 12 [1,4,0,0,6,10,0,3,11,8,7,2] [] Required := by
  refine priced 7 [(1,p 0x1320e610728d2c418820c2)] ?_
  decide +kernel

theorem step141960 : Forces 13 101 11 [1,4,0,0,6,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219881⟩, step219882⟩, True.intro⟩, True.intro⟩, step219883⟩, True.intro⟩, step219884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219885 : Forces 13 101 12 [1,4,0,0,6,0,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step219886 : Forces 13 101 12 [1,4,11,0,6,0,10,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step219887 : Forces 13 101 12 [1,4,0,11,6,0,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step219888 : Forces 13 101 12 [1,4,0,0,6,11,10,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step219889 : Forces 13 101 12 [1,4,0,0,6,0,10,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step141961 : Forces 13 101 11 [1,4,0,0,6,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219886⟩, step219887⟩, True.intro⟩, step219888⟩, True.intro⟩, True.intro⟩, step219889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141962 : Forces 13 101 11 [1,4,0,0,6,0,0,3,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step81316 : Forces 13 101 10 [1,4,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step141957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141958⟩, step141959⟩, True.intro⟩, step141960⟩, step141961⟩, True.intro⟩, step141962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38812 : Forces 13 101 9 [1,4,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81316
  decide +kernel

theorem step17426 : Forces 13 101 8 [1,4,0,0,0,6,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step38813 : Forces 13 101 9 [1,4,7,0,0,6,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step38814 : Forces 13 101 9 [1,4,7,8,0,6,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step81317 : Forces 13 101 10 [1,4,7,0,8,6,0,3,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step81318 : Forces 13 101 10 [1,4,7,9,8,6,0,3,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step81319 : Forces 13 101 10 [1,4,7,0,8,6,9,3,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81320 : Forces 13 101 10 [1,4,7,0,8,6,0,3,9,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step141963 : Forces 13 101 11 [1,4,7,0,8,6,0,3,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step141964 : Forces 13 101 11 [1,4,7,10,8,6,0,3,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step141965 : Forces 13 101 11 [1,4,7,0,8,6,10,3,0,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8a94940949c68a41842082102),(1,p 0x19316a2a52502527162106),(1,p 0x62d6)] ?_
  decide +kernel

theorem step141966 : Forces 13 101 11 [1,4,7,0,8,6,0,3,10,9,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step141967 : Forces 13 101 11 [1,4,7,0,8,6,0,3,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81321 : Forces 13 101 10 [1,4,7,0,8,6,0,3,0,9,0,2] [] Required := by
  refine splitGap ?_ step141963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141964⟩, True.intro⟩, True.intro⟩, step141965⟩, True.intro⟩, step141966⟩, True.intro⟩, step141967⟩, True.intro⟩
  decide +kernel

theorem step81322 : Forces 13 101 10 [1,4,7,0,8,6,0,3,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38815 : Forces 13 101 9 [1,4,7,0,8,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step81317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81318⟩, True.intro⟩, True.intro⟩, step81319⟩, True.intro⟩, step81320⟩, step81321⟩, step81322⟩, True.intro⟩
  decide +kernel

theorem step38816 : Forces 13 101 9 [1,4,7,0,0,6,8,3,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step38817 : Forces 13 101 9 [1,4,7,0,0,6,0,3,8,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step81323 : Forces 13 101 10 [1,4,7,0,0,6,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step81324 : Forces 13 101 10 [1,4,7,9,0,6,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step141968 : Forces 13 101 11 [1,4,7,0,9,6,0,3,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step141969 : Forces 13 101 11 [1,4,7,10,9,6,0,3,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step141970 : Forces 13 101 11 [1,4,7,0,9,6,10,3,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8a94940949c68a41842082102),(1,p 0x19316a2a52502527162106),(1,p 0x62d6)] ?_
  decide +kernel

theorem step141971 : Forces 13 101 11 [1,4,7,0,9,6,0,3,10,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b48c5a0a94730939468c41862083102),(476,p 0x19316a18b48c5a0a94730939468c41852082902),(238,p 0x19316a18b48c5a0a92730839468c41852082902),(1191,p 0x62d6)] ?_
  decide +kernel

theorem step141972 : Forces 13 101 11 [1,4,7,0,9,6,0,3,0,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step81325 : Forces 13 101 10 [1,4,7,0,9,6,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step141968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141969⟩, True.intro⟩, True.intro⟩, step141970⟩, True.intro⟩, step141971⟩, True.intro⟩, step141972⟩, True.intro⟩
  decide +kernel

theorem step81326 : Forces 13 101 10 [1,4,7,0,0,6,9,3,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81327 : Forces 13 101 10 [1,4,7,0,0,6,0,3,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81328 : Forces 13 101 10 [1,4,7,0,0,6,0,3,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step38818 : Forces 13 101 9 [1,4,7,0,0,6,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step81323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81324⟩, step81325⟩, True.intro⟩, step81326⟩, True.intro⟩, step81327⟩, True.intro⟩, step81328⟩, True.intro⟩
  decide +kernel

theorem step81329 : Forces 13 101 10 [1,4,7,0,0,6,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step81330 : Forces 13 101 10 [1,4,7,9,0,6,0,3,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step383799 : Forces 13 101 14 [1,4,7,0,9,6,0,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step383800 : Forces 13 101 14 [1,4,7,13,9,6,0,3,0,0,8,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step383801 : Forces 13 101 14 [1,4,7,0,9,6,13,3,0,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x154c94a02108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step383802 : Forces 13 101 14 [1,4,7,0,9,6,0,3,13,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x14a50839c2108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step421868 : Forces 13 101 15 [1,4,7,0,9,6,0,3,0,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step421869 : Forces 13 101 15 [1,4,7,14,9,6,0,3,0,13,8,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step421870 : Forces 13 101 15 [1,4,7,0,9,6,14,3,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step421871 : Forces 13 101 15 [1,4,7,0,9,6,0,3,14,13,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step383803 : Forces 13 101 14 [1,4,7,0,9,6,0,3,0,13,8,2] [] Required := by
  refine splitGap ?_ step421868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421869⟩, True.intro⟩, True.intro⟩, step421870⟩, True.intro⟩, step421871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313117 : Forces 13 101 13 [1,4,7,0,9,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step383799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383800⟩, True.intro⟩, True.intro⟩, step383801⟩, True.intro⟩, step383802⟩, step383803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219890 : Forces 13 101 12 [1,4,7,0,9,6,0,3,0,0,8,2] [] Required := by
  refine advance 0 3 ?_ step313117
  decide +kernel

theorem step141973 : Forces 13 101 11 [1,4,7,0,9,6,0,3,0,0,8,2] [] Required := by
  refine advance 1 3 ?_ step219890
  decide +kernel

theorem step81331 : Forces 13 101 10 [1,4,7,0,9,6,0,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141973
  decide +kernel

theorem step81332 : Forces 13 101 10 [1,4,7,0,0,6,9,3,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step81333 : Forces 13 101 10 [1,4,7,0,0,6,0,3,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step81334 : Forces 13 101 10 [1,4,7,0,0,6,0,3,0,9,8,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94941120e61a58841842082102),(1666,p 0x264a5020e71a2108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step38819 : Forces 13 101 9 [1,4,7,0,0,6,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step81329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step81330⟩, step81331⟩, True.intro⟩, step81332⟩, True.intro⟩, step81333⟩, step81334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17427 : Forces 13 101 8 [1,4,7,0,0,6,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step38813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38814⟩, step38815⟩, True.intro⟩, step38816⟩, True.intro⟩, step38817⟩, step38818⟩, step38819⟩, True.intro⟩
  decide +kernel

end Pure13L101
