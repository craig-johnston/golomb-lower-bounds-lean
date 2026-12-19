import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87218 : Forces 17 181 15 [1,3,0,0,8,0,9,0,0,10,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step87219 : Forces 17 181 15 [1,3,14,0,8,0,9,0,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step87220 : Forces 17 181 15 [1,3,0,14,8,0,9,0,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(60,p 0x42835884e5a8cb25a0e54a31441883c718838c2),(535,p 0x42835874d5a8cae520e4c8314398834518828c2),(179,p 0x4283586cc5a8cae520e4c831439882c518828c2),(238,p 0x427b5864c5a8baa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step87221 : Forces 17 181 15 [1,3,0,0,8,14,9,0,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(267,p 0x4283588505a8db25a0e29061482913c718838c2),(533,p 0x42835874c5a8caa520e250610828f2c518828c2),(133,p 0x1ad68b5ac99084091c318818c2),(800,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step107155 : Forces 17 181 16 [1,3,0,0,8,0,9,14,0,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step107156 : Forces 17 181 16 [1,3,15,0,8,0,9,14,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step107157 : Forces 17 181 16 [1,3,0,15,8,0,9,14,0,10,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step107158 : Forces 17 181 16 [1,3,0,0,8,15,9,14,0,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step107159 : Forces 17 181 16 [1,3,0,0,8,0,9,14,15,10,0,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628f2c518828c2),(1,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step135071 : Forces 17 181 17 [1,3,0,0,8,0,9,14,0,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step135072 : Forces 17 181 17 [1,3,16,0,8,0,9,14,0,10,15,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565ca4a0524e44831468a41852082902),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step135073 : Forces 17 181 17 [1,3,0,16,8,0,9,14,0,10,15,12,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x8506b0735664b4a0524e4c831439882c518828c2),(278,p 0x4273585ca4a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step135074 : Forces 17 181 17 [1,3,0,0,8,16,9,14,0,10,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step135075 : Forces 17 181 17 [1,3,0,0,8,0,9,14,16,10,15,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6ac990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step135076 : Forces 17 181 17 [1,3,0,0,8,0,9,14,0,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step107160 : Forces 17 181 16 [1,3,0,0,8,0,9,14,0,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135072⟩, step135073⟩, True.intro⟩, step135074⟩, True.intro⟩, True.intro⟩, step135075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107161 : Forces 17 181 16 [1,3,0,0,8,0,9,14,0,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step87222 : Forces 17 181 15 [1,3,0,0,8,0,9,14,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107156⟩, step107157⟩, True.intro⟩, step107158⟩, True.intro⟩, True.intro⟩, step107159⟩, True.intro⟩, step107160⟩, True.intro⟩, step107161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107162 : Forces 17 181 16 [1,3,0,0,8,0,9,0,14,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step107163 : Forces 17 181 16 [1,3,15,0,8,0,9,0,14,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step107164 : Forces 17 181 16 [1,3,0,15,8,0,9,0,14,10,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2141ac3a6ad431692e520e4c8314398834518828c2),(333,p 0x2141ac3262d431692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step107165 : Forces 17 181 16 [1,3,0,0,8,15,9,0,14,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step107166 : Forces 17 181 16 [1,3,0,0,8,0,9,15,14,10,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step135077 : Forces 17 181 17 [1,3,0,0,8,0,9,0,14,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step159739 : Forces 17 181 18 [1,3,16,0,8,0,9,0,14,10,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step159740 : Forces 17 181 18 [1,3,16,17,8,0,9,0,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step159741 : Forces 17 181 18 [1,3,16,0,8,17,9,0,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step159742 : Forces 17 181 18 [1,3,16,0,8,0,9,17,14,10,15,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735644831478a41852082902)] ?_
  decide +kernel

theorem step159743 : Forces 17 181 18 [1,3,16,0,8,0,9,0,14,10,15,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step135078 : Forces 17 181 17 [1,3,16,0,8,0,9,0,14,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step159739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159740⟩, True.intro⟩, step159741⟩, True.intro⟩, step159742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135079 : Forces 17 181 17 [1,3,0,16,8,0,9,0,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step135080 : Forces 17 181 17 [1,3,0,0,8,16,9,0,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step135081 : Forces 17 181 17 [1,3,0,0,8,0,9,16,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step135082 : Forces 17 181 17 [1,3,0,0,8,0,9,0,14,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step107167 : Forces 17 181 16 [1,3,0,0,8,0,9,0,14,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135078⟩, step135079⟩, True.intro⟩, step135080⟩, True.intro⟩, step135081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107168 : Forces 17 181 16 [1,3,0,0,8,0,9,0,14,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step87223 : Forces 17 181 15 [1,3,0,0,8,0,9,0,14,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107163⟩, step107164⟩, True.intro⟩, step107165⟩, True.intro⟩, step107166⟩, True.intro⟩, True.intro⟩, step107167⟩, True.intro⟩, step107168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107169 : Forces 17 181 16 [1,3,0,0,8,0,9,0,0,10,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step107170 : Forces 17 181 16 [1,3,15,0,8,0,9,0,0,10,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step107171 : Forces 17 181 16 [1,3,0,15,8,0,9,0,0,10,14,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d60d6accae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step107172 : Forces 17 181 16 [1,3,0,0,8,15,9,0,0,10,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step107173 : Forces 17 181 16 [1,3,0,0,8,0,9,15,0,10,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step135083 : Forces 17 181 17 [1,3,0,0,8,0,9,0,15,10,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step159744 : Forces 17 181 18 [1,3,16,0,8,0,9,0,15,10,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step159745 : Forces 17 181 18 [1,3,16,17,8,0,9,0,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step159746 : Forces 17 181 18 [1,3,16,0,8,17,9,0,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step159747 : Forces 17 181 18 [1,3,16,0,8,0,9,17,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step159748 : Forces 17 181 18 [1,3,16,0,8,0,9,0,15,10,14,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step135084 : Forces 17 181 17 [1,3,16,0,8,0,9,0,15,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step159744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159745⟩, True.intro⟩, step159746⟩, True.intro⟩, step159747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135085 : Forces 17 181 17 [1,3,0,16,8,0,9,0,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step135086 : Forces 17 181 17 [1,3,0,0,8,16,9,0,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step135087 : Forces 17 181 17 [1,3,0,0,8,0,9,16,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step135088 : Forces 17 181 17 [1,3,0,0,8,0,9,0,15,10,14,12,16,6,5,2] [] Required := by
  refine collision 8 11 11 15 39 ?_
  decide +kernel

theorem step107174 : Forces 17 181 16 [1,3,0,0,8,0,9,0,15,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step135083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135084⟩, step135085⟩, True.intro⟩, step135086⟩, True.intro⟩, step135087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107175 : Forces 17 181 16 [1,3,0,0,8,0,9,0,0,10,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step87224 : Forces 17 181 15 [1,3,0,0,8,0,9,0,0,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step107169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107170⟩, step107171⟩, True.intro⟩, step107172⟩, True.intro⟩, step107173⟩, step107174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87225 : Forces 17 181 15 [1,3,0,0,8,0,9,0,0,10,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step71281 : Forces 17 181 14 [1,3,0,0,8,0,9,0,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step87218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87219⟩, step87220⟩, True.intro⟩, step87221⟩, True.intro⟩, step87222⟩, step87223⟩, True.intro⟩, step87224⟩, True.intro⟩, step87225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52242 : Forces 17 181 13 [1,3,0,0,8,0,9,0,0,10,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71281
  decide +kernel

theorem step52243 : Forces 17 181 13 [1,3,0,0,8,0,9,0,0,10,0,0,12,6,5,2] [] Required := by
  refine priced 9999 [(842,p 0x42e9ab5195ca41c990628f34518828c2),(211,p 0x32c96b5154c841c78e628b1c318818c2),(210,p 0x32b96b51544841c78c62891c318818c2),(105,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step52244 : Forces 17 181 13 [1,3,0,0,8,0,9,0,0,0,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41ca92628f34618830c2),(4,p 0x10c283166d95cb41ca90628f34618830c2),(12,p 0x10c273166d95ca41c990628f34518828c2),(8,p 0x10b6631665754941c88e628b24418820c2),(4,p 0xdb263165d544841c78c62891c318818c2),(2,p 0x36631855321080c63091c318818c2)] ?_
  decide +kernel

theorem step52245 : Forces 17 181 13 [1,3,12,0,8,0,9,0,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a99084063182108)] ?_
  decide +kernel

theorem step52246 : Forces 17 181 13 [1,3,0,12,8,0,9,0,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(65,p 0x861418b42db2620e5c931449883c718838c2),(521,p 0x861398b36cae520e4c8314398834518828c2),(261,p 0x861358b32cae520e4c831439882c518828c2),(163,p 0x85b318b32baa4a0e44731439882c518828c2),(32,p 0xc630aa64210)] ?_
  decide +kernel

theorem step52247 : Forces 17 181 13 [1,3,0,0,8,12,9,0,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 49 [(1,p 0x861418b42db25a0e2d061482913c718838c2),(1,p 0x861418b3acae5a0e29061282913c618830c2),(1,p 0x861418b36cae5a0e290612828f34618830c2),(1,p 0x1f64c62cbaa990838b1c318818c2),(2,p 0x1b318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step52248 : Forces 17 181 13 [1,3,0,0,8,0,9,12,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b32c96940a49c990628f2c518828c2),(834,p 0x3ac98c5974c94a078c628b1c318818c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step87226 : Forces 17 181 15 [1,3,0,0,8,0,9,0,12,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step87227 : Forces 17 181 15 [1,3,14,0,8,0,9,0,12,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step87228 : Forces 17 181 15 [1,3,0,14,8,0,9,0,12,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc59931492e520e4c831439882c518828c2),(278,p 0x42e98c5992d492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step87229 : Forces 17 181 15 [1,3,0,0,8,14,9,0,12,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x430a0c59b31492e5a0e290612828f34618830c2),(334,p 0x430a0c59b31492e520e250612828f34618830c2),(666,p 0xeb263165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step87230 : Forces 17 181 15 [1,3,0,0,8,0,9,14,12,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step107176 : Forces 17 181 16 [1,3,0,0,8,0,9,0,12,14,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step107177 : Forces 17 181 16 [1,3,15,0,8,0,9,0,12,14,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step107178 : Forces 17 181 16 [1,3,0,15,8,0,9,0,12,14,10,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2184e62c631431892e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step107179 : Forces 17 181 16 [1,3,0,0,8,15,9,0,12,14,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step107180 : Forces 17 181 16 [1,3,0,0,8,0,9,15,12,14,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step135089 : Forces 17 181 17 [1,3,0,0,8,0,9,0,12,14,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step159749 : Forces 17 181 18 [1,3,16,0,8,0,9,0,12,14,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step159750 : Forces 17 181 18 [1,3,16,17,8,0,9,0,12,14,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step159751 : Forces 17 181 18 [1,3,16,0,8,17,9,0,12,14,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step159752 : Forces 17 181 18 [1,3,16,0,8,0,9,17,12,14,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159753 : Forces 17 181 18 [1,3,16,0,8,0,9,0,12,14,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step135090 : Forces 17 181 17 [1,3,16,0,8,0,9,0,12,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step159749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159750⟩, True.intro⟩, step159751⟩, True.intro⟩, step159752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135091 : Forces 17 181 17 [1,3,0,16,8,0,9,0,12,14,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step135092 : Forces 17 181 17 [1,3,0,0,8,16,9,0,12,14,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step135093 : Forces 17 181 17 [1,3,0,0,8,0,9,16,12,14,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step135094 : Forces 17 181 17 [1,3,0,0,8,0,9,0,12,14,10,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step107181 : Forces 17 181 16 [1,3,0,0,8,0,9,0,12,14,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135090⟩, step135091⟩, True.intro⟩, step135092⟩, True.intro⟩, step135093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107182 : Forces 17 181 16 [1,3,0,0,8,0,9,0,12,14,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step87231 : Forces 17 181 15 [1,3,0,0,8,0,9,0,12,14,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107177⟩, step107178⟩, True.intro⟩, step107179⟩, True.intro⟩, step107180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107181⟩, step107182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107183 : Forces 17 181 16 [1,3,0,0,8,0,9,0,12,0,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step107184 : Forces 17 181 16 [1,3,15,0,8,0,9,0,12,0,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step107185 : Forces 17 181 16 [1,3,0,15,8,0,9,0,12,0,10,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step107186 : Forces 17 181 16 [1,3,0,0,8,15,9,0,12,0,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step107187 : Forces 17 181 16 [1,3,0,0,8,0,9,15,12,0,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step135095 : Forces 17 181 17 [1,3,0,0,8,0,9,0,12,15,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step135096 : Forces 17 181 17 [1,3,16,0,8,0,9,0,12,15,10,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42835841ab2e520e4c831478a41852082902),(1667,p 0x1084063182108)] ?_
  decide +kernel

theorem step135097 : Forces 17 181 17 [1,3,0,16,8,0,9,0,12,15,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step135098 : Forces 17 181 17 [1,3,0,0,8,16,9,0,12,15,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step135099 : Forces 17 181 17 [1,3,0,0,8,0,9,16,12,15,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step135100 : Forces 17 181 17 [1,3,0,0,8,0,9,0,12,15,10,14,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step107188 : Forces 17 181 16 [1,3,0,0,8,0,9,0,12,15,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step135095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135096⟩, step135097⟩, True.intro⟩, step135098⟩, True.intro⟩, step135099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107189 : Forces 17 181 16 [1,3,0,0,8,0,9,0,12,0,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step87232 : Forces 17 181 15 [1,3,0,0,8,0,9,0,12,0,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step107183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107184⟩, step107185⟩, True.intro⟩, step107186⟩, True.intro⟩, step107187⟩, True.intro⟩, step107188⟩, True.intro⟩, True.intro⟩, step107189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87233 : Forces 17 181 15 [1,3,0,0,8,0,9,0,12,0,10,0,14,6,5,2] [] Required := by
  refine priced 10000 [(213,p 0x21418b3662925cb41c990628f34518828c2),(374,p 0x21398b3662925ca41c990628f34518828c2),(213,p 0x21398b3662925ca41c990628f2c518828c2),(53,p 0x1b318b2e5a9254941c88e628d2c418820c2),(427,p 0x318c2e52924c841c78e628b1c318818c2),(187,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step71282 : Forces 17 181 14 [1,3,0,0,8,0,9,0,12,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87227⟩, step87228⟩, True.intro⟩, step87229⟩, True.intro⟩, step87230⟩, True.intro⟩, step87231⟩, True.intro⟩, step87232⟩, step87233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52249 : Forces 17 181 13 [1,3,0,0,8,0,9,0,12,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71282
  decide +kernel

theorem step87234 : Forces 17 181 15 [1,3,0,0,8,0,9,0,0,12,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step87235 : Forces 17 181 15 [1,3,14,0,8,0,9,0,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step87236 : Forces 17 181 15 [1,3,0,14,8,0,9,0,0,12,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step87237 : Forces 17 181 15 [1,3,0,0,8,14,9,0,0,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step107190 : Forces 17 181 16 [1,3,0,0,8,0,9,14,0,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step107191 : Forces 17 181 16 [1,3,15,0,8,0,9,14,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step107192 : Forces 17 181 16 [1,3,0,15,8,0,9,14,0,12,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step107193 : Forces 17 181 16 [1,3,0,0,8,15,9,14,0,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step107194 : Forces 17 181 16 [1,3,0,0,8,0,9,14,15,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135101 : Forces 17 181 17 [1,3,0,0,8,0,9,14,0,12,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step135102 : Forces 17 181 17 [1,3,16,0,8,0,9,14,0,12,10,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step135103 : Forces 17 181 17 [1,3,0,16,8,0,9,14,0,12,10,15,0,6,5,2] [] Required := by
  refine priced 10002 [(112,p 0x10a0d6106ac7b5464c4a05a4e54931441883c718838c2),(113,p 0x10a0d6106ac735464c4a05a4e54931441883c618830c2),(674,p 0x8506b0735664b4a0524e44831439882c518828c2),(786,p 0x12948631818c6)] ?_
  decide +kernel

theorem step135104 : Forces 17 181 17 [1,3,0,0,8,16,9,14,0,12,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step159754 : Forces 17 181 18 [1,3,0,0,8,0,9,14,16,12,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step173112 : Forces 17 181 19 [1,3,17,0,8,0,9,14,16,12,10,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step173113 : Forces 17 181 19 [1,3,17,18,8,0,9,14,16,12,10,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 38 ?_
  decide +kernel

theorem step173114 : Forces 17 181 19 [1,3,17,0,8,18,9,14,16,12,10,15,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0xe6b42908)] ?_
  decide +kernel

theorem step173115 : Forces 17 181 19 [1,3,17,0,8,0,9,14,16,12,10,15,18,6,5,2] [] Required := by
  refine collision 6 9 11 14 39 ?_
  decide +kernel

theorem step159755 : Forces 17 181 18 [1,3,17,0,8,0,9,14,16,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173113⟩, True.intro⟩, step173114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159756 : Forces 17 181 18 [1,3,0,17,8,0,9,14,16,12,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step159757 : Forces 17 181 18 [1,3,0,0,8,17,9,14,16,12,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step159758 : Forces 17 181 18 [1,3,0,0,8,0,9,14,16,12,10,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step135105 : Forces 17 181 17 [1,3,0,0,8,0,9,14,16,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step159754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159755⟩, step159756⟩, True.intro⟩, step159757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135106 : Forces 17 181 17 [1,3,0,0,8,0,9,14,0,12,10,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step107195 : Forces 17 181 16 [1,3,0,0,8,0,9,14,0,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135102⟩, step135103⟩, True.intro⟩, step135104⟩, True.intro⟩, True.intro⟩, step135105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107196 : Forces 17 181 16 [1,3,0,0,8,0,9,14,0,12,10,0,15,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x109cc58c628b96940a49c990628f2c518828c2),(477,p 0xc98c58a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step87238 : Forces 17 181 15 [1,3,0,0,8,0,9,14,0,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107191⟩, step107192⟩, True.intro⟩, step107193⟩, True.intro⟩, True.intro⟩, step107194⟩, True.intro⟩, True.intro⟩, step107195⟩, step107196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107197 : Forces 17 181 16 [1,3,0,0,8,0,9,0,14,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step107198 : Forces 17 181 16 [1,3,15,0,8,0,9,0,14,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step135107 : Forces 17 181 17 [1,3,0,15,8,0,9,0,14,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step135108 : Forces 17 181 17 [1,3,16,15,8,0,9,0,14,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step135109 : Forces 17 181 17 [1,3,0,15,8,16,9,0,14,12,10,0,0,6,5,2] [] Required := by
  refine priced 28 [(1,p 0x10c28316398a18c4972d0714830941442083c718838c2),(1,p 0x10c28316398a18c4972d0714830941442083c618830c2)] ?_
  decide +kernel

theorem step135110 : Forces 17 181 17 [1,3,0,15,8,0,9,16,14,12,10,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863124c831439882c518828c2)] ?_
  decide +kernel

theorem step135111 : Forces 17 181 17 [1,3,0,15,8,0,9,0,14,12,10,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step135112 : Forces 17 181 17 [1,3,0,15,8,0,9,0,14,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step107199 : Forces 17 181 16 [1,3,0,15,8,0,9,0,14,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step135107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135108⟩, True.intro⟩, True.intro⟩, step135109⟩, True.intro⟩, step135110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135111⟩, step135112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107200 : Forces 17 181 16 [1,3,0,0,8,15,9,0,14,12,10,0,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x2185062c83143589325a0e2d061482913c718838c2),(1,p 0x2185062c731431892e5a0e29061282913c618830c2),(1,p 0x1f64c62c990838b1c318818c2),(3,p 0x1d64c62c890838b1c318818c2)] ?_
  decide +kernel

theorem step107201 : Forces 17 181 16 [1,3,0,0,8,0,9,15,14,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135113 : Forces 17 181 17 [1,3,0,0,8,0,9,0,14,12,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step159759 : Forces 17 181 18 [1,3,16,0,8,0,9,0,14,12,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step159760 : Forces 17 181 18 [1,3,16,17,8,0,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step159761 : Forces 17 181 18 [1,3,16,0,8,17,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step159762 : Forces 17 181 18 [1,3,16,0,8,0,9,17,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159763 : Forces 17 181 18 [1,3,16,0,8,0,9,0,14,12,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step135114 : Forces 17 181 17 [1,3,16,0,8,0,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step159759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159760⟩, True.intro⟩, step159761⟩, True.intro⟩, step159762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159764 : Forces 17 181 18 [1,3,0,16,8,0,9,0,14,12,10,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step159765 : Forces 17 181 18 [1,3,17,16,8,0,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step159766 : Forces 17 181 18 [1,3,0,16,8,17,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step159767 : Forces 17 181 18 [1,3,0,16,8,0,9,17,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159768 : Forces 17 181 18 [1,3,0,16,8,0,9,0,14,12,10,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e549314398834618830c2),(4,p 0x2e5a0e548314398834618830c2),(12,p 0x2e520e4c8314398834518828c2),(8,p 0x15250722398a24418820c2),(4,p 0x1121071e318a1c318818c2),(2,p 0x8420318c1c318818c2)] ?_
  decide +kernel

theorem step135115 : Forces 17 181 17 [1,3,0,16,8,0,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step159764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159765⟩, True.intro⟩, True.intro⟩, step159766⟩, True.intro⟩, step159767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135116 : Forces 17 181 17 [1,3,0,0,8,16,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step135117 : Forces 17 181 17 [1,3,0,0,8,0,9,16,14,12,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step135118 : Forces 17 181 17 [1,3,0,0,8,0,9,0,14,12,10,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step107202 : Forces 17 181 16 [1,3,0,0,8,0,9,0,14,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step135113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135114⟩, step135115⟩, True.intro⟩, step135116⟩, True.intro⟩, step135117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107203 : Forces 17 181 16 [1,3,0,0,8,0,9,0,14,12,10,0,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step87239 : Forces 17 181 15 [1,3,0,0,8,0,9,0,14,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step107197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107198⟩, step107199⟩, True.intro⟩, step107200⟩, True.intro⟩, step107201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107202⟩, step107203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107204 : Forces 17 181 16 [1,3,0,0,8,0,9,0,0,12,10,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41ca92628f34618830c2),(4,p 0x42835841ab1ad5195cb41ca90628f34618830c2),(12,p 0x42835839ab1ad5195ca41c990628f34518828c2),(8,p 0x109ad61754941c88e628b24418820c2),(4,p 0x1ad69544841c78c62891c318818c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step107205 : Forces 17 181 16 [1,3,15,0,8,0,9,0,0,12,10,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step107206 : Forces 17 181 16 [1,3,0,15,8,0,9,0,0,12,10,14,0,6,5,2] [] Required := by
  refine priced 10000 [(111,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(778,p 0x10a0d60e6accae520e44831439882c518828c2),(444,p 0x6b5a55121071e318a1c318818c2),(445,p 0x4c8420318c)] ?_
  decide +kernel

theorem step107207 : Forces 17 181 16 [1,3,0,0,8,15,9,0,0,12,10,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step107208 : Forces 17 181 16 [1,3,0,0,8,0,9,15,0,12,10,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step135119 : Forces 17 181 17 [1,3,0,0,8,0,9,0,15,12,10,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step135120 : Forces 17 181 17 [1,3,16,0,8,0,9,0,15,12,10,14,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x42835839ab2e520e44831478a41852082902),(1429,p 0x39ad22420e3c63142908)] ?_
  decide +kernel

theorem step135121 : Forces 17 181 17 [1,3,0,16,8,0,9,0,15,12,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step135122 : Forces 17 181 17 [1,3,0,0,8,16,9,0,15,12,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step159769 : Forces 17 181 18 [1,3,0,0,8,0,9,16,15,12,10,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8a92628f34618830c2),(4,p 0x2141ac20d58d6a8a90628f34618830c2),(12,p 0x2141ac1cd58d6a8990628f34518828c2),(8,p 0x84d6b088e628b24418820c2),(4,p 0xd6b478c62891c318818c2),(2,p 0x35ad0c63091c318818c2)] ?_
  decide +kernel

theorem step173116 : Forces 17 181 19 [1,3,17,0,8,0,9,16,15,12,10,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step173117 : Forces 17 181 19 [1,3,17,18,8,0,9,16,15,12,10,14,0,6,5,2] [] Required := by
  refine collision 2 5 7 10 43 ?_
  decide +kernel

theorem step173118 : Forces 17 181 19 [1,3,17,0,8,18,9,16,15,12,10,14,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step173119 : Forces 17 181 19 [1,3,17,0,8,0,9,16,15,12,10,14,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step159770 : Forces 17 181 18 [1,3,17,0,8,0,9,16,15,12,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step173116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173117⟩, True.intro⟩, step173118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159771 : Forces 17 181 18 [1,3,0,17,8,0,9,16,15,12,10,14,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step159772 : Forces 17 181 18 [1,3,0,0,8,17,9,16,15,12,10,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step159773 : Forces 17 181 18 [1,3,0,0,8,0,9,16,15,12,10,14,17,6,5,2] [] Required := by
  refine collision 8 11 11 14 37 ?_
  decide +kernel

theorem step135123 : Forces 17 181 17 [1,3,0,0,8,0,9,16,15,12,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step159769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159770⟩, step159771⟩, True.intro⟩, step159772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135124 : Forces 17 181 17 [1,3,0,0,8,0,9,0,15,12,10,14,16,6,5,2] [] Required := by
  refine collision 8 10 12 15 27 ?_
  decide +kernel

theorem step107209 : Forces 17 181 16 [1,3,0,0,8,0,9,0,15,12,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step135119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135120⟩, step135121⟩, True.intro⟩, step135122⟩, True.intro⟩, step135123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107210 : Forces 17 181 16 [1,3,0,0,8,0,9,0,0,12,10,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1964b41ca92628f34618830c2),(4,p 0x195cb41ca90628f34618830c2),(12,p 0x195ca41c990628f34518828c2),(8,p 0x1754941c88e628b24418820c2),(4,p 0x1544841c78c62891c318818c2),(2,p 0x1321080c63091c318818c2)] ?_
  decide +kernel

theorem step87240 : Forces 17 181 15 [1,3,0,0,8,0,9,0,0,12,10,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step107204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107205⟩, step107206⟩, True.intro⟩, step107207⟩, True.intro⟩, step107208⟩, step107209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87241 : Forces 17 181 15 [1,3,0,0,8,0,9,0,0,12,10,0,14,6,5,2] [] Required := by
  refine priced 3 [(1,p 0xd98c5954c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71283 : Forces 17 181 14 [1,3,0,0,8,0,9,0,0,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87235⟩, step87236⟩, True.intro⟩, step87237⟩, True.intro⟩, step87238⟩, step87239⟩, True.intro⟩, True.intro⟩, step87240⟩, step87241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52250 : Forces 17 181 13 [1,3,0,0,8,0,9,0,0,12,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71283
  decide +kernel

theorem step52251 : Forces 17 181 13 [1,3,0,0,8,0,9,0,0,0,10,12,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x8506b083566d95ca41c990628f34518828c2),(1539,p 0xaa6421018c61218c6),(769,p 0x2a990840631818c6)] ?_
  decide +kernel

theorem step52252 : Forces 17 181 13 [1,3,0,0,8,0,9,0,0,0,10,0,12,6,5,2] [] Required := by
  refine priced 9999 [(288,p 0x4283166d95cb41c990628f34518828c2),(36,p 0x427b166d95ca41c990628f34518828c2),(144,p 0x4273166d95ca41c990628f34518828c2),(287,p 0x4273166d95ca41c990628f2c518828c2),(36,p 0x4273166575ca41c890628d2c518828c2),(108,p 0x3263165d54c841c78e628b24318818c2),(360,p 0x63185d54c841c78e628b24318818c2),(72,p 0x63185d54c841c78e628b1c318818c2),(36,p 0x63185d544841c78c62891c318818c2),(72,p 0x63185d344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step28684 : Forces 17 181 12 [1,3,0,0,8,0,9,0,0,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52245⟩, step52246⟩, True.intro⟩, step52247⟩, True.intro⟩, step52248⟩, step52249⟩, step52250⟩, True.intro⟩, step52251⟩, step52252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11600 : Forces 17 181 11 [1,3,0,0,8,0,9,0,0,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28684
  decide +kernel

theorem step11601 : Forces 17 181 11 [1,3,0,0,8,0,9,0,0,0,0,10,0,6,5,2] [] Required := by
  refine priced 999996 [(22222,p 0x10a0d62185b64c41ca9462913c718838c2),(44445,p 0x10a0d61d6595ca41c990628f2c518828c2),(17777,p 0x10a0d61d65954a41c890628f2c518828c2),(35556,p 0x5d54c8420318c1c318818c2)] ?_
  decide +kernel

theorem step11602 : Forces 17 181 11 [1,3,0,0,8,0,9,0,0,0,0,0,10,6,5,2] [] Required := by
  refine priced 10004 [(57,p 0x85d6d95ca41c992628f34518828c2),(680,p 0x85d6d95ca41c990628f34518828c2),(57,p 0x85b65754a41c990628f2c518828c2),(8,p 0x6d965754941c890628d24418820c2),(105,p 0x6d965754941c88e628b24418820c2),(57,p 0x6d95d754941c88e628b24418820c2),(8,p 0x6d95d754941c88e628b24318818c2),(81,p 0x6d95d754941c78e628b1c318818c2),(8,p 0x6d95d54c941c78e628b1c318818c2),(259,p 0x6595d544841c78c62891c318818c2),(8,p 0x6575d544841c78c62891c318818c2)] ?_
  decide +kernel

end Pure17L181
