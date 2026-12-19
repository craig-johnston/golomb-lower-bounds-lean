import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46793 : Forces 13 101 9 [3,1,0,0,0,0,6,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step46794 : Forces 13 101 9 [3,1,8,0,0,0,6,5,0,7,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e58841842082102)] ?_
  decide +kernel

theorem step96014 : Forces 13 101 10 [3,1,0,8,0,0,6,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96015 : Forces 13 101 10 [3,1,9,8,0,0,6,5,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step96016 : Forces 13 101 10 [3,1,0,8,9,0,6,5,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step160690 : Forces 13 101 11 [3,1,0,8,0,9,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160691 : Forces 13 101 11 [3,1,10,8,0,9,6,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160692 : Forces 13 101 11 [3,1,0,8,10,9,6,5,0,7,0,2] [] Required := by
  refine priced 15 [(1,p 0xc98b519312818938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step160693 : Forces 13 101 11 [3,1,0,8,0,9,6,5,10,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step399852 : Forces 13 101 14 [3,1,0,8,0,9,6,5,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399853 : Forces 13 101 14 [3,1,13,8,0,9,6,5,0,7,10,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430542 : Forces 13 101 15 [3,1,0,8,13,9,6,5,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430543 : Forces 13 101 15 [3,1,14,8,13,9,6,5,0,7,10,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step430544 : Forces 13 101 15 [3,1,0,8,13,9,6,5,14,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step399854 : Forces 13 101 14 [3,1,0,8,13,9,6,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step430542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399855 : Forces 13 101 14 [3,1,0,8,0,9,6,5,13,7,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step341316 : Forces 13 101 13 [3,1,0,8,0,9,6,5,0,7,10,2] [] Required := by
  refine splitGap ?_ step399852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399853⟩, True.intro⟩, step399854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245323 : Forces 13 101 12 [3,1,0,8,0,9,6,5,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step341316
  decide +kernel

theorem step160694 : Forces 13 101 11 [3,1,0,8,0,9,6,5,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step245323
  decide +kernel

theorem step96017 : Forces 13 101 10 [3,1,0,8,0,9,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160691⟩, True.intro⟩, step160692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160693⟩, True.intro⟩, step160694⟩, True.intro⟩
  decide +kernel

theorem step96018 : Forces 13 101 10 [3,1,0,8,0,0,6,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step96019 : Forces 13 101 10 [3,1,0,8,0,0,6,5,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46795 : Forces 13 101 9 [3,1,0,8,0,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step96014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96015⟩, True.intro⟩, step96016⟩, step96017⟩, True.intro⟩, True.intro⟩, step96018⟩, True.intro⟩, step96019⟩, True.intro⟩
  decide +kernel

theorem step96020 : Forces 13 101 10 [3,1,0,0,8,0,6,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step96021 : Forces 13 101 10 [3,1,9,0,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step96022 : Forces 13 101 10 [3,1,0,9,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step96023 : Forces 13 101 10 [3,1,0,0,8,9,6,5,0,7,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step96024 : Forces 13 101 10 [3,1,0,0,8,0,6,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step96025 : Forces 13 101 10 [3,1,0,0,8,0,6,5,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46796 : Forces 13 101 9 [3,1,0,0,8,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step96020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96021⟩, step96022⟩, True.intro⟩, step96023⟩, True.intro⟩, True.intro⟩, step96024⟩, True.intro⟩, step96025⟩, True.intro⟩
  decide +kernel

theorem step96026 : Forces 13 101 10 [3,1,0,0,0,8,6,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step96027 : Forces 13 101 10 [3,1,9,0,0,8,6,5,0,7,0,2] [] Required := by
  refine priced 10007 [(216,p 0x3262d464c4a0524e29262689041882083902),(258,p 0x3262d454a4a04a4e25261e58841842082102),(431,p 0xc98b51525281a58841842082102),(259,p 0xc98b51525281a48841842082102),(733,p 0xc96b51525281a2108),(689,p 0xc96b51325281a2108)] ?_
  decide +kernel

theorem step160695 : Forces 13 101 11 [3,1,0,9,0,8,6,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step160696 : Forces 13 101 11 [3,1,10,9,0,8,6,5,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step160697 : Forces 13 101 11 [3,1,0,9,10,8,6,5,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step160698 : Forces 13 101 11 [3,1,0,9,0,8,6,5,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step160699 : Forces 13 101 11 [3,1,0,9,0,8,6,5,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step96028 : Forces 13 101 10 [3,1,0,9,0,8,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160696⟩, True.intro⟩, step160697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160698⟩, True.intro⟩, step160699⟩, True.intro⟩
  decide +kernel

theorem step96029 : Forces 13 101 10 [3,1,0,0,9,8,6,5,0,7,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step96030 : Forces 13 101 10 [3,1,0,0,0,8,6,5,9,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step96031 : Forces 13 101 10 [3,1,0,0,0,8,6,5,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step46797 : Forces 13 101 9 [3,1,0,0,0,8,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step96026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96027⟩, step96028⟩, step96029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96030⟩, True.intro⟩, step96031⟩, True.intro⟩
  decide +kernel

theorem step46798 : Forces 13 101 9 [3,1,0,0,0,0,6,5,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step96032 : Forces 13 101 10 [3,1,0,0,0,0,6,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step96033 : Forces 13 101 10 [3,1,9,0,0,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step341317 : Forces 13 101 13 [3,1,0,9,0,0,6,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step341318 : Forces 13 101 13 [3,1,12,9,0,0,6,5,0,7,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c94a08962948),(1,p 0x4c94a06962948)] ?_
  decide +kernel

theorem step399856 : Forces 13 101 14 [3,1,0,9,12,0,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399857 : Forces 13 101 14 [3,1,13,9,12,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430545 : Forces 13 101 15 [3,1,0,9,12,13,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430546 : Forces 13 101 15 [3,1,14,9,12,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430547 : Forces 13 101 15 [3,1,0,9,12,13,6,5,14,7,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step399858 : Forces 13 101 14 [3,1,0,9,12,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step430545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399859 : Forces 13 101 14 [3,1,0,9,12,0,6,5,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341319 : Forces 13 101 13 [3,1,0,9,12,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step399856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399857⟩, True.intro⟩, True.intro⟩, step399858⟩, True.intro⟩, True.intro⟩, step399859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399860 : Forces 13 101 14 [3,1,0,9,0,12,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399861 : Forces 13 101 14 [3,1,13,9,0,12,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430548 : Forces 13 101 15 [3,1,0,9,13,12,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430549 : Forces 13 101 15 [3,1,14,9,13,12,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430550 : Forces 13 101 15 [3,1,0,9,13,12,6,5,14,7,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step399862 : Forces 13 101 14 [3,1,0,9,13,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step430548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399863 : Forces 13 101 14 [3,1,0,9,0,12,6,5,13,7,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341320 : Forces 13 101 13 [3,1,0,9,0,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step399860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399861⟩, True.intro⟩, step399862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341321 : Forces 13 101 13 [3,1,0,9,0,0,6,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245324 : Forces 13 101 12 [3,1,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step341317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341318⟩, True.intro⟩, step341319⟩, step341320⟩, True.intro⟩, True.intro⟩, step341321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160700 : Forces 13 101 11 [3,1,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step245324
  decide +kernel

theorem step96034 : Forces 13 101 10 [3,1,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160700
  decide +kernel

theorem step341322 : Forces 13 101 13 [3,1,0,0,9,0,6,5,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step341323 : Forces 13 101 13 [3,1,12,0,9,0,6,5,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step399864 : Forces 13 101 14 [3,1,0,12,9,0,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399865 : Forces 13 101 14 [3,1,13,12,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430551 : Forces 13 101 15 [3,1,0,12,9,13,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430552 : Forces 13 101 15 [3,1,14,12,9,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430553 : Forces 13 101 15 [3,1,0,12,9,13,6,5,14,7,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step399866 : Forces 13 101 14 [3,1,0,12,9,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step430551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399867 : Forces 13 101 14 [3,1,0,12,9,0,6,5,13,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341324 : Forces 13 101 13 [3,1,0,12,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step399864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399865⟩, True.intro⟩, True.intro⟩, step399866⟩, True.intro⟩, True.intro⟩, step399867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399868 : Forces 13 101 14 [3,1,0,0,9,12,6,5,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step399869 : Forces 13 101 14 [3,1,13,0,9,12,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430554 : Forces 13 101 15 [3,1,0,13,9,12,6,5,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430555 : Forces 13 101 15 [3,1,14,13,9,12,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430556 : Forces 13 101 15 [3,1,0,13,9,12,6,5,14,7,8,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step399870 : Forces 13 101 14 [3,1,0,13,9,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step430554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399871 : Forces 13 101 14 [3,1,0,0,9,12,6,5,13,7,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341325 : Forces 13 101 13 [3,1,0,0,9,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step399868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399869⟩, step399870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341326 : Forces 13 101 13 [3,1,0,0,9,0,6,5,12,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step245325 : Forces 13 101 12 [3,1,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step341322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step341323⟩, step341324⟩, True.intro⟩, step341325⟩, True.intro⟩, True.intro⟩, step341326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160701 : Forces 13 101 11 [3,1,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step245325
  decide +kernel

theorem step96035 : Forces 13 101 10 [3,1,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160701
  decide +kernel

theorem step96036 : Forces 13 101 10 [3,1,0,0,0,9,6,5,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step96037 : Forces 13 101 10 [3,1,0,0,0,0,6,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step46799 : Forces 13 101 9 [3,1,0,0,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step96032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96033⟩, step96034⟩, step96035⟩, step96036⟩, True.intro⟩, True.intro⟩, step96037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20433 : Forces 13 101 8 [3,1,0,0,0,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step46793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46794⟩, step46795⟩, step46796⟩, step46797⟩, True.intro⟩, True.intro⟩, step46798⟩, True.intro⟩, step46799⟩, True.intro⟩
  decide +kernel

end Pure13L101
