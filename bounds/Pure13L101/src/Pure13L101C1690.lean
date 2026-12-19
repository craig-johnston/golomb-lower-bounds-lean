import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step152547 : Forces 13 101 11 [1,7,0,0,6,0,9,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step233176 : Forces 13 101 12 [1,7,10,0,6,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step233177 : Forces 13 101 12 [1,7,10,11,6,0,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step233178 : Forces 13 101 12 [1,7,10,0,6,11,9,4,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step328066 : Forces 13 101 13 [1,7,10,0,6,0,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step328067 : Forces 13 101 13 [1,7,10,12,6,0,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step328068 : Forces 13 101 13 [1,7,10,0,6,12,9,4,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328069 : Forces 13 101 13 [1,7,10,0,6,0,9,4,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233179 : Forces 13 101 12 [1,7,10,0,6,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328067⟩, True.intro⟩, step328068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328070 : Forces 13 101 13 [1,7,10,0,6,0,9,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step328071 : Forces 13 101 13 [1,7,10,12,6,0,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step328072 : Forces 13 101 13 [1,7,10,0,6,12,9,4,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328073 : Forces 13 101 13 [1,7,10,0,6,0,9,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233180 : Forces 13 101 12 [1,7,10,0,6,0,9,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328071⟩, True.intro⟩, step328072⟩, True.intro⟩, True.intro⟩, step328073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152548 : Forces 13 101 11 [1,7,10,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233177⟩, True.intro⟩, step233178⟩, True.intro⟩, True.intro⟩, step233179⟩, step233180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233181 : Forces 13 101 12 [1,7,0,10,6,0,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step328074 : Forces 13 101 13 [1,7,11,10,6,0,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step328075 : Forces 13 101 13 [1,7,11,10,6,12,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step328076 : Forces 13 101 13 [1,7,11,10,6,0,9,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step428069 : Forces 13 101 15 [1,7,11,10,6,0,9,4,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step428070 : Forces 13 101 15 [1,7,11,10,6,14,9,4,0,12,3,2] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step428071 : Forces 13 101 15 [1,7,11,10,6,0,9,4,14,12,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step393909 : Forces 13 101 14 [1,7,11,10,6,0,9,4,0,12,3,2] [] Required := by
  refine splitGap ?_ step428069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428070⟩, True.intro⟩, True.intro⟩, step428071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328077 : Forces 13 101 13 [1,7,11,10,6,0,9,4,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step393909
  decide +kernel

theorem step233182 : Forces 13 101 12 [1,7,11,10,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328075⟩, True.intro⟩, True.intro⟩, step328076⟩, step328077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328078 : Forces 13 101 13 [1,7,0,10,6,11,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328079 : Forces 13 101 13 [1,7,12,10,6,11,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step328080 : Forces 13 101 13 [1,7,0,10,6,11,9,4,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step328081 : Forces 13 101 13 [1,7,0,10,6,11,9,4,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233183 : Forces 13 101 12 [1,7,0,10,6,11,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328080⟩, step328081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328082 : Forces 13 101 13 [1,7,0,10,6,0,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step428072 : Forces 13 101 15 [1,7,12,10,6,0,9,4,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428073 : Forces 13 101 15 [1,7,12,10,6,14,9,4,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step428074 : Forces 13 101 15 [1,7,12,10,6,0,9,4,11,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393910 : Forces 13 101 14 [1,7,12,10,6,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step428072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328083 : Forces 13 101 13 [1,7,12,10,6,0,9,4,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step393910
  decide +kernel

theorem step328084 : Forces 13 101 13 [1,7,0,10,6,12,9,4,11,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328085 : Forces 13 101 13 [1,7,0,10,6,0,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233184 : Forces 13 101 12 [1,7,0,10,6,0,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328083⟩, True.intro⟩, True.intro⟩, step328084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233185 : Forces 13 101 12 [1,7,0,10,6,0,9,4,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152549 : Forces 13 101 11 [1,7,0,10,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233182⟩, True.intro⟩, True.intro⟩, step233183⟩, True.intro⟩, True.intro⟩, step233184⟩, step233185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233186 : Forces 13 101 12 [1,7,0,0,6,10,9,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step233187 : Forces 13 101 12 [1,7,11,0,6,10,9,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step328086 : Forces 13 101 13 [1,7,0,11,6,10,9,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328087 : Forces 13 101 13 [1,7,12,11,6,10,9,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step328088 : Forces 13 101 13 [1,7,0,11,6,10,9,4,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step328089 : Forces 13 101 13 [1,7,0,11,6,10,9,4,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233188 : Forces 13 101 12 [1,7,0,11,6,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328088⟩, step328089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328090 : Forces 13 101 13 [1,7,0,0,6,10,9,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328091 : Forces 13 101 13 [1,7,12,0,6,10,9,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step328092 : Forces 13 101 13 [1,7,0,12,6,10,9,4,11,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328093 : Forces 13 101 13 [1,7,0,0,6,10,9,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233189 : Forces 13 101 12 [1,7,0,0,6,10,9,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328091⟩, step328092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233190 : Forces 13 101 12 [1,7,0,0,6,10,9,4,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152550 : Forces 13 101 11 [1,7,0,0,6,10,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233187⟩, step233188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233189⟩, step233190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233191 : Forces 13 101 12 [1,7,0,0,6,0,9,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step328094 : Forces 13 101 13 [1,7,11,0,6,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step328095 : Forces 13 101 13 [1,7,11,12,6,0,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328096 : Forces 13 101 13 [1,7,11,0,6,12,9,4,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328097 : Forces 13 101 13 [1,7,11,0,6,0,9,4,10,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step233192 : Forces 13 101 12 [1,7,11,0,6,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328095⟩, True.intro⟩, step328096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328098 : Forces 13 101 13 [1,7,0,11,6,0,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step328099 : Forces 13 101 13 [1,7,12,11,6,0,9,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328100 : Forces 13 101 13 [1,7,0,11,6,12,9,4,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328101 : Forces 13 101 13 [1,7,0,11,6,0,9,4,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233193 : Forces 13 101 12 [1,7,0,11,6,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328099⟩, True.intro⟩, True.intro⟩, step328100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328102 : Forces 13 101 13 [1,7,0,0,6,11,9,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328103 : Forces 13 101 13 [1,7,12,0,6,11,9,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step328104 : Forces 13 101 13 [1,7,0,12,6,11,9,4,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328105 : Forces 13 101 13 [1,7,0,0,6,11,9,4,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233194 : Forces 13 101 12 [1,7,0,0,6,11,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328103⟩, step328104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233195 : Forces 13 101 12 [1,7,0,0,6,0,9,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152551 : Forces 13 101 11 [1,7,0,0,6,0,9,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233192⟩, step233193⟩, True.intro⟩, step233194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152552 : Forces 13 101 11 [1,7,0,0,6,0,9,4,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step89677 : Forces 13 101 10 [1,7,0,0,6,0,9,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152548⟩, step152549⟩, True.intro⟩, step152550⟩, True.intro⟩, True.intro⟩, step152551⟩, step152552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152553 : Forces 13 101 11 [1,7,0,0,6,0,0,4,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step233196 : Forces 13 101 12 [1,7,10,0,6,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step233197 : Forces 13 101 12 [1,7,10,11,6,0,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step233198 : Forces 13 101 12 [1,7,10,0,6,11,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step328106 : Forces 13 101 13 [1,7,10,0,6,0,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step328107 : Forces 13 101 13 [1,7,10,12,6,0,11,4,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step328108 : Forces 13 101 13 [1,7,10,0,6,12,11,4,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step328109 : Forces 13 101 13 [1,7,10,0,6,0,11,4,9,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233199 : Forces 13 101 12 [1,7,10,0,6,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328107⟩, True.intro⟩, step328108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233200 : Forces 13 101 12 [1,7,10,0,6,0,0,4,9,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x44f18c5162106),(1,p 0x113463142908)] ?_
  decide +kernel

theorem step152554 : Forces 13 101 11 [1,7,10,0,6,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233197⟩, True.intro⟩, step233198⟩, step233199⟩, True.intro⟩, True.intro⟩, step233200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233201 : Forces 13 101 12 [1,7,0,10,6,0,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step328110 : Forces 13 101 13 [1,7,11,10,6,0,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step328111 : Forces 13 101 13 [1,7,11,10,6,12,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328112 : Forces 13 101 13 [1,7,11,10,6,0,12,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step328113 : Forces 13 101 13 [1,7,11,10,6,0,0,4,9,12,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step233202 : Forces 13 101 12 [1,7,11,10,6,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328111⟩, step328112⟩, True.intro⟩, True.intro⟩, step328113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328114 : Forces 13 101 13 [1,7,0,10,6,11,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428075 : Forces 13 101 15 [1,7,12,10,6,11,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428076 : Forces 13 101 15 [1,7,12,10,6,11,14,4,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428077 : Forces 13 101 15 [1,7,12,10,6,11,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393911 : Forces 13 101 14 [1,7,12,10,6,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428076⟩, True.intro⟩, True.intro⟩, step428077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328115 : Forces 13 101 13 [1,7,12,10,6,11,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393911
  decide +kernel

theorem step328116 : Forces 13 101 13 [1,7,0,10,6,11,12,4,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step328117 : Forces 13 101 13 [1,7,0,10,6,11,0,4,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233203 : Forces 13 101 12 [1,7,0,10,6,11,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328116⟩, True.intro⟩, True.intro⟩, step328117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328118 : Forces 13 101 13 [1,7,0,10,6,0,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step428078 : Forces 13 101 15 [1,7,12,10,6,0,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428079 : Forces 13 101 15 [1,7,12,10,6,14,11,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step428080 : Forces 13 101 15 [1,7,12,10,6,0,11,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393912 : Forces 13 101 14 [1,7,12,10,6,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328119 : Forces 13 101 13 [1,7,12,10,6,0,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393912
  decide +kernel

theorem step328120 : Forces 13 101 13 [1,7,0,10,6,12,11,4,9,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328121 : Forces 13 101 13 [1,7,0,10,6,0,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233204 : Forces 13 101 12 [1,7,0,10,6,0,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328119⟩, True.intro⟩, True.intro⟩, step328120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233205 : Forces 13 101 12 [1,7,0,10,6,0,0,4,9,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step152555 : Forces 13 101 11 [1,7,0,10,6,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233202⟩, True.intro⟩, True.intro⟩, step233203⟩, step233204⟩, True.intro⟩, True.intro⟩, step233205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233206 : Forces 13 101 12 [1,7,0,0,6,10,0,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328122 : Forces 13 101 13 [1,7,11,0,6,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328123 : Forces 13 101 13 [1,7,11,12,6,10,0,4,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step328124 : Forces 13 101 13 [1,7,11,0,6,10,12,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328125 : Forces 13 101 13 [1,7,11,0,6,10,0,4,9,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step233207 : Forces 13 101 12 [1,7,11,0,6,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328123⟩, True.intro⟩, True.intro⟩, step328124⟩, True.intro⟩, True.intro⟩, step328125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328126 : Forces 13 101 13 [1,7,0,11,6,10,0,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step428081 : Forces 13 101 15 [1,7,12,11,6,10,0,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428082 : Forces 13 101 15 [1,7,12,11,6,10,14,4,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428083 : Forces 13 101 15 [1,7,12,11,6,10,0,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393913 : Forces 13 101 14 [1,7,12,11,6,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428082⟩, True.intro⟩, True.intro⟩, step428083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328127 : Forces 13 101 13 [1,7,12,11,6,10,0,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393913
  decide +kernel

theorem step328128 : Forces 13 101 13 [1,7,0,11,6,10,12,4,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step328129 : Forces 13 101 13 [1,7,0,11,6,10,0,4,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233208 : Forces 13 101 12 [1,7,0,11,6,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328128⟩, True.intro⟩, True.intro⟩, step328129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328130 : Forces 13 101 13 [1,7,0,0,6,10,11,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step428084 : Forces 13 101 15 [1,7,12,0,6,10,11,4,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428085 : Forces 13 101 15 [1,7,12,14,6,10,11,4,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step428086 : Forces 13 101 15 [1,7,12,0,6,10,11,4,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step393914 : Forces 13 101 14 [1,7,12,0,6,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step428084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328131 : Forces 13 101 13 [1,7,12,0,6,10,11,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393914
  decide +kernel

theorem step328132 : Forces 13 101 13 [1,7,0,12,6,10,11,4,9,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328133 : Forces 13 101 13 [1,7,0,0,6,10,11,4,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step233209 : Forces 13 101 12 [1,7,0,0,6,10,11,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328131⟩, step328132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233210 : Forces 13 101 12 [1,7,0,0,6,10,0,4,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step152556 : Forces 13 101 11 [1,7,0,0,6,10,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233207⟩, step233208⟩, True.intro⟩, True.intro⟩, step233209⟩, True.intro⟩, True.intro⟩, step233210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233211 : Forces 13 101 12 [1,7,0,0,6,0,10,4,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step328134 : Forces 13 101 13 [1,7,11,0,6,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step328135 : Forces 13 101 13 [1,7,11,12,6,0,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328136 : Forces 13 101 13 [1,7,11,0,6,12,10,4,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step328137 : Forces 13 101 13 [1,7,11,0,6,0,10,4,9,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step233212 : Forces 13 101 12 [1,7,11,0,6,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328135⟩, True.intro⟩, step328136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328138 : Forces 13 101 13 [1,7,0,11,6,0,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step328139 : Forces 13 101 13 [1,7,12,11,6,0,10,4,9,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step328140 : Forces 13 101 13 [1,7,0,11,6,12,10,4,9,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328141 : Forces 13 101 13 [1,7,0,11,6,0,10,4,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233213 : Forces 13 101 12 [1,7,0,11,6,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328139⟩, True.intro⟩, True.intro⟩, step328140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328142 : Forces 13 101 13 [1,7,0,0,6,11,10,4,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step442897 : Forces 13 101 16 [1,7,12,0,6,11,10,4,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442898 : Forces 13 101 16 [1,7,12,15,6,11,10,4,9,0,3,2] [] Required := by
  refine collision 1 4 5 9 34 ?_
  decide +kernel

theorem step442899 : Forces 13 101 16 [1,7,12,0,6,11,10,4,9,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step428087 : Forces 13 101 15 [1,7,12,0,6,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step442897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393915 : Forces 13 101 14 [1,7,12,0,6,11,10,4,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step428087
  decide +kernel

theorem step328143 : Forces 13 101 13 [1,7,12,0,6,11,10,4,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step393915
  decide +kernel

theorem step328144 : Forces 13 101 13 [1,7,0,12,6,11,10,4,9,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step328145 : Forces 13 101 13 [1,7,0,0,6,11,10,4,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233214 : Forces 13 101 12 [1,7,0,0,6,11,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step328142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328143⟩, step328144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233215 : Forces 13 101 12 [1,7,0,0,6,0,10,4,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step152557 : Forces 13 101 11 [1,7,0,0,6,0,10,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step233211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233212⟩, step233213⟩, True.intro⟩, step233214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152558 : Forces 13 101 11 [1,7,0,0,6,0,0,4,9,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89678 : Forces 13 101 10 [1,7,0,0,6,0,0,4,9,0,3,2] [] Required := by
  refine splitGap ?_ step152553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152554⟩, step152555⟩, True.intro⟩, step152556⟩, step152557⟩, True.intro⟩, True.intro⟩, step152558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152559 : Forces 13 101 11 [1,7,0,0,6,0,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step152560 : Forces 13 101 11 [1,7,10,0,6,0,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step233216 : Forces 13 101 12 [1,7,0,10,6,0,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step233217 : Forces 13 101 12 [1,7,11,10,6,0,0,4,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step393916 : Forces 13 101 14 [1,7,0,10,6,11,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442900 : Forces 13 101 16 [1,7,13,10,6,11,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442901 : Forces 13 101 16 [1,7,13,10,6,11,15,4,0,9,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step442902 : Forces 13 101 16 [1,7,13,10,6,11,0,4,15,9,3,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step428088 : Forces 13 101 15 [1,7,13,10,6,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442901⟩, True.intro⟩, step442902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393917 : Forces 13 101 14 [1,7,13,10,6,11,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428088
  decide +kernel

theorem step393918 : Forces 13 101 14 [1,7,0,10,6,11,13,4,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step393919 : Forces 13 101 14 [1,7,0,10,6,11,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step328146 : Forces 13 101 13 [1,7,0,10,6,11,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393918⟩, True.intro⟩, step393919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233218 : Forces 13 101 12 [1,7,0,10,6,11,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328146
  decide +kernel

theorem step233219 : Forces 13 101 12 [1,7,0,10,6,0,11,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step233220 : Forces 13 101 12 [1,7,0,10,6,0,0,4,11,9,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] ?_
  decide +kernel

theorem step152561 : Forces 13 101 11 [1,7,0,10,6,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233217⟩, True.intro⟩, True.intro⟩, step233218⟩, step233219⟩, True.intro⟩, step233220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233221 : Forces 13 101 12 [1,7,0,0,6,10,0,4,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step393920 : Forces 13 101 14 [1,7,11,0,6,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step393921 : Forces 13 101 14 [1,7,11,13,6,10,0,4,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step393922 : Forces 13 101 14 [1,7,11,0,6,10,13,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step393923 : Forces 13 101 14 [1,7,11,0,6,10,0,4,13,9,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step328147 : Forces 13 101 13 [1,7,11,0,6,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393921⟩, True.intro⟩, True.intro⟩, step393922⟩, True.intro⟩, step393923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233222 : Forces 13 101 12 [1,7,11,0,6,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328147
  decide +kernel

theorem step393924 : Forces 13 101 14 [1,7,0,11,6,10,0,4,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442903 : Forces 13 101 16 [1,7,13,11,6,10,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442904 : Forces 13 101 16 [1,7,13,11,6,10,15,4,0,9,3,2] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step442905 : Forces 13 101 16 [1,7,13,11,6,10,0,4,15,9,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step428089 : Forces 13 101 15 [1,7,13,11,6,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442904⟩, True.intro⟩, step442905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393925 : Forces 13 101 14 [1,7,13,11,6,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428089
  decide +kernel

theorem step393926 : Forces 13 101 14 [1,7,0,11,6,10,13,4,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step393927 : Forces 13 101 14 [1,7,0,11,6,10,0,4,13,9,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step328148 : Forces 13 101 13 [1,7,0,11,6,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step393924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393926⟩, True.intro⟩, step393927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233223 : Forces 13 101 12 [1,7,0,11,6,10,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328148
  decide +kernel

theorem step233224 : Forces 13 101 12 [1,7,0,0,6,10,11,4,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step233225 : Forces 13 101 12 [1,7,0,0,6,10,0,4,11,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step152562 : Forces 13 101 11 [1,7,0,0,6,10,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step233221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233222⟩, step233223⟩, True.intro⟩, True.intro⟩, step233224⟩, True.intro⟩, step233225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152563 : Forces 13 101 11 [1,7,0,0,6,0,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152564 : Forces 13 101 11 [1,7,0,0,6,0,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89679 : Forces 13 101 10 [1,7,0,0,6,0,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152560⟩, step152561⟩, True.intro⟩, step152562⟩, step152563⟩, True.intro⟩, step152564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
