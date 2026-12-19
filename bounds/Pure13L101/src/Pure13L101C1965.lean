import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46849 : Forces 13 101 9 [3,1,0,0,0,0,7,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step46850 : Forces 13 101 9 [3,1,8,0,0,0,7,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step96129 : Forces 13 101 10 [3,1,0,8,0,0,7,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96130 : Forces 13 101 10 [3,1,9,8,0,0,7,5,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step160800 : Forces 13 101 11 [3,1,0,8,9,0,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step160801 : Forces 13 101 11 [3,1,10,8,9,0,7,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step160802 : Forces 13 101 11 [3,1,0,8,9,10,7,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step160803 : Forces 13 101 11 [3,1,0,8,9,0,7,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160804 : Forces 13 101 11 [3,1,0,8,9,0,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step96131 : Forces 13 101 10 [3,1,0,8,9,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160801⟩, True.intro⟩, True.intro⟩, step160802⟩, True.intro⟩, True.intro⟩, step160803⟩, True.intro⟩, step160804⟩, True.intro⟩
  decide +kernel

theorem step160805 : Forces 13 101 11 [3,1,0,8,0,9,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160806 : Forces 13 101 11 [3,1,10,8,0,9,7,5,0,6,0,2] [] Required := by
  refine priced 10004 [(541,p 0x19316a326250292714931118a40c51862882942),(270,p 0x19316a2a525025271a2948),(1081,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step160807 : Forces 13 101 11 [3,1,0,8,10,9,7,5,0,6,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step160808 : Forces 13 101 11 [3,1,0,8,0,9,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step160809 : Forces 13 101 11 [3,1,0,8,0,9,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step96132 : Forces 13 101 10 [3,1,0,8,0,9,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160806⟩, True.intro⟩, step160807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160808⟩, True.intro⟩, step160809⟩, True.intro⟩
  decide +kernel

theorem step96133 : Forces 13 101 10 [3,1,0,8,0,0,7,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step160810 : Forces 13 101 11 [3,1,0,8,0,0,7,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160811 : Forces 13 101 11 [3,1,10,8,0,0,7,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399990 : Forces 13 101 14 [3,1,0,8,10,0,7,5,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399991 : Forces 13 101 14 [3,1,13,8,10,0,7,5,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430601 : Forces 13 101 15 [3,1,0,8,10,13,7,5,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430602 : Forces 13 101 15 [3,1,14,8,10,13,7,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430603 : Forces 13 101 15 [3,1,0,8,10,13,7,5,14,6,9,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step399992 : Forces 13 101 14 [3,1,0,8,10,13,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step430601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399993 : Forces 13 101 14 [3,1,0,8,10,0,7,5,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step341424 : Forces 13 101 13 [3,1,0,8,10,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step399990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399991⟩, True.intro⟩, True.intro⟩, step399992⟩, True.intro⟩, True.intro⟩, step399993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245384 : Forces 13 101 12 [3,1,0,8,10,0,7,5,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step341424
  decide +kernel

theorem step160812 : Forces 13 101 11 [3,1,0,8,10,0,7,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step245384
  decide +kernel

theorem step160813 : Forces 13 101 11 [3,1,0,8,0,10,7,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step160814 : Forces 13 101 11 [3,1,0,8,0,0,7,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96134 : Forces 13 101 10 [3,1,0,8,0,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step160810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160811⟩, True.intro⟩, step160812⟩, step160813⟩, True.intro⟩, True.intro⟩, step160814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46851 : Forces 13 101 9 [3,1,0,8,0,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96130⟩, True.intro⟩, step96131⟩, step96132⟩, True.intro⟩, True.intro⟩, step96133⟩, True.intro⟩, step96134⟩, True.intro⟩
  decide +kernel

theorem step96135 : Forces 13 101 10 [3,1,0,0,8,0,7,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96136 : Forces 13 101 10 [3,1,9,0,8,0,7,5,0,6,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d464a4a0524e44831468a41852082902),(228,p 0x3262d464a4a0524e44831458a41852082102),(1136,p 0x3262d454a4a04a4e44731458841842082102),(682,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step160815 : Forces 13 101 11 [3,1,0,9,8,0,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step160816 : Forces 13 101 11 [3,1,10,9,8,0,7,5,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step160817 : Forces 13 101 11 [3,1,0,9,8,10,7,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step160818 : Forces 13 101 11 [3,1,0,9,8,0,7,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160819 : Forces 13 101 11 [3,1,0,9,8,0,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step96137 : Forces 13 101 10 [3,1,0,9,8,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160816⟩, True.intro⟩, True.intro⟩, step160817⟩, True.intro⟩, True.intro⟩, step160818⟩, True.intro⟩, step160819⟩, True.intro⟩
  decide +kernel

theorem step160820 : Forces 13 101 11 [3,1,0,0,8,9,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step160821 : Forces 13 101 11 [3,1,10,0,8,9,7,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8a94940949c68a41852082102),(1,p 0x3262d454a4a04a4e2c420c2104),(2,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step160822 : Forces 13 101 11 [3,1,0,10,8,9,7,5,0,6,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step160823 : Forces 13 101 11 [3,1,0,0,8,9,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step160824 : Forces 13 101 11 [3,1,0,0,8,9,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step96138 : Forces 13 101 10 [3,1,0,0,8,9,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160821⟩, step160822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160823⟩, True.intro⟩, step160824⟩, True.intro⟩
  decide +kernel

theorem step96139 : Forces 13 101 10 [3,1,0,0,8,0,7,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step160825 : Forces 13 101 11 [3,1,0,0,8,0,7,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160826 : Forces 13 101 11 [3,1,10,0,8,0,7,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399994 : Forces 13 101 14 [3,1,0,10,8,0,7,5,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399995 : Forces 13 101 14 [3,1,13,10,8,0,7,5,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430604 : Forces 13 101 15 [3,1,0,10,8,13,7,5,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430605 : Forces 13 101 15 [3,1,14,10,8,13,7,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430606 : Forces 13 101 15 [3,1,0,10,8,13,7,5,14,6,9,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step399996 : Forces 13 101 14 [3,1,0,10,8,13,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step430604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399997 : Forces 13 101 14 [3,1,0,10,8,0,7,5,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step341425 : Forces 13 101 13 [3,1,0,10,8,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step399994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399995⟩, True.intro⟩, True.intro⟩, step399996⟩, True.intro⟩, True.intro⟩, step399997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245385 : Forces 13 101 12 [3,1,0,10,8,0,7,5,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step341425
  decide +kernel

theorem step160827 : Forces 13 101 11 [3,1,0,10,8,0,7,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step245385
  decide +kernel

theorem step160828 : Forces 13 101 11 [3,1,0,0,8,10,7,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step160829 : Forces 13 101 11 [3,1,0,0,8,0,7,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96140 : Forces 13 101 10 [3,1,0,0,8,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step160825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160826⟩, step160827⟩, True.intro⟩, step160828⟩, True.intro⟩, True.intro⟩, step160829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46852 : Forces 13 101 9 [3,1,0,0,8,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96136⟩, step96137⟩, True.intro⟩, step96138⟩, True.intro⟩, True.intro⟩, step96139⟩, True.intro⟩, step96140⟩, True.intro⟩
  decide +kernel

theorem step96141 : Forces 13 101 10 [3,1,0,0,0,8,7,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96142 : Forces 13 101 10 [3,1,9,0,0,8,7,5,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step160830 : Forces 13 101 11 [3,1,0,9,0,8,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160831 : Forces 13 101 11 [3,1,10,9,0,8,7,5,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step160832 : Forces 13 101 11 [3,1,0,9,10,8,7,5,0,6,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8c98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step160833 : Forces 13 101 11 [3,1,0,9,0,8,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step160834 : Forces 13 101 11 [3,1,0,9,0,8,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step96143 : Forces 13 101 10 [3,1,0,9,0,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step160830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160831⟩, True.intro⟩, step160832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160833⟩, True.intro⟩, step160834⟩, True.intro⟩
  decide +kernel

theorem step96144 : Forces 13 101 10 [3,1,0,0,9,8,7,5,0,6,0,2] [] Required := by
  refine priced 10000 [(238,p 0x3262d464c4a0624e292612929134618830c2),(714,p 0xc98b515292812938d24418820c2),(953,p 0x64c5a8a92940b1c318818c2),(476,p 0xc5ac2108)] ?_
  decide +kernel

theorem step96145 : Forces 13 101 10 [3,1,0,0,0,8,7,5,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step96146 : Forces 13 101 10 [3,1,0,0,0,8,7,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step46853 : Forces 13 101 9 [3,1,0,0,0,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step96141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96142⟩, step96143⟩, step96144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96145⟩, True.intro⟩, step96146⟩, True.intro⟩
  decide +kernel

theorem step46854 : Forces 13 101 9 [3,1,0,0,0,0,7,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step96147 : Forces 13 101 10 [3,1,0,0,0,0,7,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step96148 : Forces 13 101 10 [3,1,9,0,0,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245386 : Forces 13 101 12 [3,1,0,9,0,0,7,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245387 : Forces 13 101 12 [3,1,11,9,0,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step399998 : Forces 13 101 14 [3,1,0,9,11,0,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399999 : Forces 13 101 14 [3,1,13,9,11,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step400000 : Forces 13 101 14 [3,1,0,9,11,13,7,5,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step400001 : Forces 13 101 14 [3,1,0,9,11,0,7,5,13,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341426 : Forces 13 101 13 [3,1,0,9,11,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step399998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399999⟩, True.intro⟩, True.intro⟩, step400000⟩, True.intro⟩, True.intro⟩, step400001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245388 : Forces 13 101 12 [3,1,0,9,11,0,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step341426
  decide +kernel

theorem step400002 : Forces 13 101 14 [3,1,0,9,0,11,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400003 : Forces 13 101 14 [3,1,13,9,0,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443785 : Forces 13 101 16 [3,1,0,9,13,11,7,5,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443786 : Forces 13 101 16 [3,1,15,9,13,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443787 : Forces 13 101 16 [3,1,0,9,13,11,7,5,15,6,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step430607 : Forces 13 101 15 [3,1,0,9,13,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step443785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400004 : Forces 13 101 14 [3,1,0,9,13,11,7,5,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step430607
  decide +kernel

theorem step400005 : Forces 13 101 14 [3,1,0,9,0,11,7,5,13,6,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341427 : Forces 13 101 13 [3,1,0,9,0,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step400002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400003⟩, True.intro⟩, step400004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245389 : Forces 13 101 12 [3,1,0,9,0,11,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step341427
  decide +kernel

theorem step245390 : Forces 13 101 12 [3,1,0,9,0,0,7,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step160835 : Forces 13 101 11 [3,1,0,9,0,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step245386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245387⟩, True.intro⟩, step245388⟩, step245389⟩, True.intro⟩, True.intro⟩, step245390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96149 : Forces 13 101 10 [3,1,0,9,0,0,7,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160835
  decide +kernel

theorem step245391 : Forces 13 101 12 [3,1,0,0,9,0,7,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245392 : Forces 13 101 12 [3,1,11,0,9,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400006 : Forces 13 101 14 [3,1,0,11,9,0,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400007 : Forces 13 101 14 [3,1,13,11,9,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step400008 : Forces 13 101 14 [3,1,0,11,9,13,7,5,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step400009 : Forces 13 101 14 [3,1,0,11,9,0,7,5,13,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341428 : Forces 13 101 13 [3,1,0,11,9,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step400006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400007⟩, True.intro⟩, True.intro⟩, step400008⟩, True.intro⟩, True.intro⟩, step400009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245393 : Forces 13 101 12 [3,1,0,11,9,0,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step341428
  decide +kernel

theorem step400010 : Forces 13 101 14 [3,1,0,0,9,11,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400011 : Forces 13 101 14 [3,1,13,0,9,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step443788 : Forces 13 101 16 [3,1,0,13,9,11,7,5,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443789 : Forces 13 101 16 [3,1,15,13,9,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step443790 : Forces 13 101 16 [3,1,0,13,9,11,7,5,15,6,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step430608 : Forces 13 101 15 [3,1,0,13,9,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step443788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400012 : Forces 13 101 14 [3,1,0,13,9,11,7,5,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step430608
  decide +kernel

theorem step400013 : Forces 13 101 14 [3,1,0,0,9,11,7,5,13,6,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step341429 : Forces 13 101 13 [3,1,0,0,9,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step400010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400011⟩, step400012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245394 : Forces 13 101 12 [3,1,0,0,9,11,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step341429
  decide +kernel

theorem step245395 : Forces 13 101 12 [3,1,0,0,9,0,7,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step160836 : Forces 13 101 11 [3,1,0,0,9,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step245391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245392⟩, step245393⟩, True.intro⟩, step245394⟩, True.intro⟩, True.intro⟩, step245395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96150 : Forces 13 101 10 [3,1,0,0,9,0,7,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step160836
  decide +kernel

theorem step96151 : Forces 13 101 10 [3,1,0,0,0,9,7,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step96152 : Forces 13 101 10 [3,1,0,0,0,0,7,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step46855 : Forces 13 101 9 [3,1,0,0,0,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step96147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96148⟩, step96149⟩, step96150⟩, step96151⟩, True.intro⟩, True.intro⟩, step96152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20448 : Forces 13 101 8 [3,1,0,0,0,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step46849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46850⟩, step46851⟩, step46852⟩, step46853⟩, True.intro⟩, True.intro⟩, step46854⟩, True.intro⟩, step46855⟩, True.intro⟩
  decide +kernel

theorem step20449 : Forces 13 101 8 [3,1,0,0,0,0,0,5,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

theorem step46856 : Forces 13 101 9 [3,1,0,0,0,0,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step46857 : Forces 13 101 9 [3,1,8,0,0,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step160837 : Forces 13 101 11 [3,1,0,8,0,0,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step160838 : Forces 13 101 11 [3,1,10,8,0,0,0,5,0,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step245396 : Forces 13 101 12 [3,1,0,8,10,0,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245397 : Forces 13 101 12 [3,1,11,8,10,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341430 : Forces 13 101 13 [3,1,0,8,10,11,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341431 : Forces 13 101 13 [3,1,12,8,10,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430609 : Forces 13 101 15 [3,1,0,8,10,11,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430610 : Forces 13 101 15 [3,1,14,8,10,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430611 : Forces 13 101 15 [3,1,0,8,10,11,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400014 : Forces 13 101 14 [3,1,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341432 : Forces 13 101 13 [3,1,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400014
  decide +kernel

theorem step341433 : Forces 13 101 13 [3,1,0,8,10,11,0,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step245398 : Forces 13 101 12 [3,1,0,8,10,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341432⟩, True.intro⟩, step341433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341434 : Forces 13 101 13 [3,1,0,8,10,0,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341435 : Forces 13 101 13 [3,1,12,8,10,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430612 : Forces 13 101 15 [3,1,0,8,10,12,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430613 : Forces 13 101 15 [3,1,14,8,10,12,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430614 : Forces 13 101 15 [3,1,0,8,10,12,11,5,14,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step400015 : Forces 13 101 14 [3,1,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341436 : Forces 13 101 13 [3,1,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400015
  decide +kernel

theorem step341437 : Forces 13 101 13 [3,1,0,8,10,0,11,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step245399 : Forces 13 101 12 [3,1,0,8,10,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341435⟩, True.intro⟩, True.intro⟩, step341436⟩, True.intro⟩, True.intro⟩, step341437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245400 : Forces 13 101 12 [3,1,0,8,10,0,0,5,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step160839 : Forces 13 101 11 [3,1,0,8,10,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step245396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245397⟩, True.intro⟩, True.intro⟩, step245398⟩, step245399⟩, True.intro⟩, step245400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245401 : Forces 13 101 12 [3,1,0,8,0,10,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245402 : Forces 13 101 12 [3,1,11,8,0,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341438 : Forces 13 101 13 [3,1,0,8,11,10,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341439 : Forces 13 101 13 [3,1,12,8,11,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430615 : Forces 13 101 15 [3,1,0,8,11,10,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430616 : Forces 13 101 15 [3,1,14,8,11,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430617 : Forces 13 101 15 [3,1,0,8,11,10,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400016 : Forces 13 101 14 [3,1,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341440 : Forces 13 101 13 [3,1,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400016
  decide +kernel

theorem step341441 : Forces 13 101 13 [3,1,0,8,11,10,0,5,12,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x4c839841ca2c418820c2)] ?_
  decide +kernel

theorem step245403 : Forces 13 101 12 [3,1,0,8,11,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341440⟩, True.intro⟩, step341441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341442 : Forces 13 101 13 [3,1,0,8,0,10,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341443 : Forces 13 101 13 [3,1,12,8,0,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430618 : Forces 13 101 15 [3,1,0,8,12,10,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430619 : Forces 13 101 15 [3,1,14,8,12,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430620 : Forces 13 101 15 [3,1,0,8,12,10,11,5,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step400017 : Forces 13 101 14 [3,1,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341444 : Forces 13 101 13 [3,1,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400017
  decide +kernel

theorem step341445 : Forces 13 101 13 [3,1,0,8,0,10,11,5,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245404 : Forces 13 101 12 [3,1,0,8,0,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341443⟩, True.intro⟩, step341444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245405 : Forces 13 101 12 [3,1,0,8,0,10,0,5,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160840 : Forces 13 101 11 [3,1,0,8,0,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step245401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245402⟩, True.intro⟩, step245403⟩, True.intro⟩, step245404⟩, True.intro⟩, step245405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160841 : Forces 13 101 11 [3,1,0,8,0,0,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step160842 : Forces 13 101 11 [3,1,0,8,0,0,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96153 : Forces 13 101 10 [3,1,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step160837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160838⟩, True.intro⟩, step160839⟩, step160840⟩, step160841⟩, True.intro⟩, step160842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46858 : Forces 13 101 9 [3,1,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step96153
  decide +kernel

theorem step160843 : Forces 13 101 11 [3,1,0,0,8,0,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step160844 : Forces 13 101 11 [3,1,10,0,8,0,0,5,0,6,7,2] [] Required := by
  refine priced 10000 [(476,p 0xc98941544731468a41852082902),(953,p 0xa9494113463142108),(476,p 0xa92940f3463142108),(4285,p 0x3c63182108)] ?_
  decide +kernel

theorem step245406 : Forces 13 101 12 [3,1,0,10,8,0,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step245407 : Forces 13 101 12 [3,1,11,10,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341446 : Forces 13 101 13 [3,1,0,10,8,11,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341447 : Forces 13 101 13 [3,1,12,10,8,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430621 : Forces 13 101 15 [3,1,0,10,8,11,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430622 : Forces 13 101 15 [3,1,14,10,8,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430623 : Forces 13 101 15 [3,1,0,10,8,11,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400018 : Forces 13 101 14 [3,1,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341448 : Forces 13 101 13 [3,1,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400018
  decide +kernel

theorem step341449 : Forces 13 101 13 [3,1,0,10,8,11,0,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step245408 : Forces 13 101 12 [3,1,0,10,8,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341448⟩, True.intro⟩, step341449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341450 : Forces 13 101 13 [3,1,0,10,8,0,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step341451 : Forces 13 101 13 [3,1,12,10,8,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430624 : Forces 13 101 15 [3,1,0,10,8,12,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430625 : Forces 13 101 15 [3,1,14,10,8,12,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430626 : Forces 13 101 15 [3,1,0,10,8,12,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step400019 : Forces 13 101 14 [3,1,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341452 : Forces 13 101 13 [3,1,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400019
  decide +kernel

theorem step341453 : Forces 13 101 13 [3,1,0,10,8,0,11,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step245409 : Forces 13 101 12 [3,1,0,10,8,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341451⟩, True.intro⟩, True.intro⟩, step341452⟩, True.intro⟩, True.intro⟩, step341453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245410 : Forces 13 101 12 [3,1,0,10,8,0,0,5,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step160845 : Forces 13 101 11 [3,1,0,10,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step245406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245407⟩, True.intro⟩, True.intro⟩, step245408⟩, step245409⟩, True.intro⟩, step245410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245411 : Forces 13 101 12 [3,1,0,0,8,10,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245412 : Forces 13 101 12 [3,1,11,0,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341454 : Forces 13 101 13 [3,1,0,11,8,10,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341455 : Forces 13 101 13 [3,1,12,11,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430627 : Forces 13 101 15 [3,1,0,11,8,10,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430628 : Forces 13 101 15 [3,1,14,11,8,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430629 : Forces 13 101 15 [3,1,0,11,8,10,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400020 : Forces 13 101 14 [3,1,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341456 : Forces 13 101 13 [3,1,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400020
  decide +kernel

theorem step341457 : Forces 13 101 13 [3,1,0,11,8,10,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step245413 : Forces 13 101 12 [3,1,0,11,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341456⟩, True.intro⟩, step341457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341458 : Forces 13 101 13 [3,1,0,0,8,10,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341459 : Forces 13 101 13 [3,1,12,0,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430630 : Forces 13 101 15 [3,1,0,12,8,10,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430631 : Forces 13 101 15 [3,1,14,12,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430632 : Forces 13 101 15 [3,1,0,12,8,10,11,5,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step400021 : Forces 13 101 14 [3,1,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341460 : Forces 13 101 13 [3,1,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400021
  decide +kernel

theorem step341461 : Forces 13 101 13 [3,1,0,0,8,10,11,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step245414 : Forces 13 101 12 [3,1,0,0,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341459⟩, step341460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245415 : Forces 13 101 12 [3,1,0,0,8,10,0,5,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step160846 : Forces 13 101 11 [3,1,0,0,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step245411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245412⟩, step245413⟩, True.intro⟩, True.intro⟩, step245414⟩, True.intro⟩, step245415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160847 : Forces 13 101 11 [3,1,0,0,8,0,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step160848 : Forces 13 101 11 [3,1,0,0,8,0,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96154 : Forces 13 101 10 [3,1,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step160843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160844⟩, step160845⟩, True.intro⟩, step160846⟩, step160847⟩, True.intro⟩, step160848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46859 : Forces 13 101 9 [3,1,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step96154
  decide +kernel

theorem step160849 : Forces 13 101 11 [3,1,0,0,0,8,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step160850 : Forces 13 101 11 [3,1,10,0,0,8,0,5,0,6,7,2] [] Required := by
  refine priced 10000 [(435,p 0xc94941120e61a68841842082102),(435,p 0xa92941120e61a68841842082102),(434,p 0xa92941120e61a58841842082102),(1087,p 0xa9294111ce61a2108),(1522,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step245416 : Forces 13 101 12 [3,1,0,10,0,8,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step245417 : Forces 13 101 12 [3,1,11,10,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341462 : Forces 13 101 13 [3,1,0,10,11,8,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341463 : Forces 13 101 13 [3,1,12,10,11,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430633 : Forces 13 101 15 [3,1,0,10,11,8,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430634 : Forces 13 101 15 [3,1,14,10,11,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430635 : Forces 13 101 15 [3,1,0,10,11,8,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400022 : Forces 13 101 14 [3,1,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341464 : Forces 13 101 13 [3,1,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400022
  decide +kernel

theorem step341465 : Forces 13 101 13 [3,1,0,10,11,8,0,5,12,6,7,2] [] Required := by
  refine priced 7 [(1,p 0x4c839841ca2c418820c2)] ?_
  decide +kernel

theorem step245418 : Forces 13 101 12 [3,1,0,10,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341464⟩, True.intro⟩, step341465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341466 : Forces 13 101 13 [3,1,0,10,0,8,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step341467 : Forces 13 101 13 [3,1,12,10,0,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430636 : Forces 13 101 15 [3,1,0,10,12,8,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430637 : Forces 13 101 15 [3,1,14,10,12,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430638 : Forces 13 101 15 [3,1,0,10,12,8,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step400023 : Forces 13 101 14 [3,1,0,10,12,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341468 : Forces 13 101 13 [3,1,0,10,12,8,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400023
  decide +kernel

theorem step341469 : Forces 13 101 13 [3,1,0,10,0,8,11,5,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step245419 : Forces 13 101 12 [3,1,0,10,0,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341467⟩, True.intro⟩, step341468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245420 : Forces 13 101 12 [3,1,0,10,0,8,0,5,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step160851 : Forces 13 101 11 [3,1,0,10,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step245416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245417⟩, True.intro⟩, step245418⟩, True.intro⟩, step245419⟩, True.intro⟩, step245420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245421 : Forces 13 101 12 [3,1,0,0,10,8,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245422 : Forces 13 101 12 [3,1,11,0,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step341470 : Forces 13 101 13 [3,1,0,11,10,8,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step341471 : Forces 13 101 13 [3,1,12,11,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430639 : Forces 13 101 15 [3,1,0,11,10,8,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430640 : Forces 13 101 15 [3,1,14,11,10,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430641 : Forces 13 101 15 [3,1,0,11,10,8,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step400024 : Forces 13 101 14 [3,1,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341472 : Forces 13 101 13 [3,1,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400024
  decide +kernel

theorem step341473 : Forces 13 101 13 [3,1,0,11,10,8,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step245423 : Forces 13 101 12 [3,1,0,11,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341472⟩, True.intro⟩, step341473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341474 : Forces 13 101 13 [3,1,0,0,10,8,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step341475 : Forces 13 101 13 [3,1,12,0,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430642 : Forces 13 101 15 [3,1,0,12,10,8,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430643 : Forces 13 101 15 [3,1,14,12,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430644 : Forces 13 101 15 [3,1,0,12,10,8,11,5,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step400025 : Forces 13 101 14 [3,1,0,12,10,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step430642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341476 : Forces 13 101 13 [3,1,0,12,10,8,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step400025
  decide +kernel

theorem step341477 : Forces 13 101 13 [3,1,0,0,10,8,11,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step245424 : Forces 13 101 12 [3,1,0,0,10,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step341474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341475⟩, step341476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245425 : Forces 13 101 12 [3,1,0,0,10,8,0,5,11,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step160852 : Forces 13 101 11 [3,1,0,0,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step245421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245422⟩, step245423⟩, True.intro⟩, True.intro⟩, step245424⟩, True.intro⟩, step245425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160853 : Forces 13 101 11 [3,1,0,0,0,8,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step160854 : Forces 13 101 11 [3,1,0,0,0,8,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step96155 : Forces 13 101 10 [3,1,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step160849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160850⟩, step160851⟩, step160852⟩, True.intro⟩, step160853⟩, True.intro⟩, step160854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46860 : Forces 13 101 9 [3,1,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step96155
  decide +kernel

theorem step46861 : Forces 13 101 9 [3,1,0,0,0,0,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step46862 : Forces 13 101 9 [3,1,0,0,0,0,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step20450 : Forces 13 101 8 [3,1,0,0,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step46856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46857⟩, step46858⟩, step46859⟩, step46860⟩, step46861⟩, True.intro⟩, step46862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20451 : Forces 13 101 8 [3,1,0,0,0,0,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20452 : Forces 13 101 8 [3,1,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
