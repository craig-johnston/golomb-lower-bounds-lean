import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11479 : Forces 13 101 8 [1,5,0,2,0,0,4,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step11480 : Forces 13 101 8 [1,5,7,2,0,0,4,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step11481 : Forces 13 101 8 [1,5,0,2,7,0,4,0,0,0,0,3] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11482 : Forces 13 101 8 [1,5,0,2,0,7,4,0,0,0,0,3] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x64a5284210)] ?_
  decide +kernel

theorem step25384 : Forces 13 101 9 [1,5,0,2,0,0,4,7,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step25385 : Forces 13 101 9 [1,5,8,2,0,0,4,7,0,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step25386 : Forces 13 101 9 [1,5,0,2,8,0,4,7,0,0,0,3] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step25387 : Forces 13 101 9 [1,5,0,2,0,8,4,7,0,0,0,3] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step25388 : Forces 13 101 9 [1,5,0,2,0,0,4,7,8,0,0,3] [] Required := by
  refine priced 10002 [(698,p 0x659314916a40a51c9a241482c518828c2),(232,p 0x659314916a40a51c99e31482c418820c2),(117,p 0x32c94a48a52099a314824418820c2),(116,p 0x32c94a48a520896294824418820c2),(116,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step56162 : Forces 13 101 10 [1,5,0,2,0,0,4,7,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56163 : Forces 13 101 10 [1,5,9,2,0,0,4,7,0,8,0,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step56164 : Forces 13 101 10 [1,5,0,2,9,0,4,7,0,8,0,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step56165 : Forces 13 101 10 [1,5,0,2,0,9,4,7,0,8,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e252622414834518828c2),(1,p 0x19316a2a525025271a314824418820c2)] ?_
  decide +kernel

theorem step56166 : Forces 13 101 10 [1,5,0,2,0,0,4,7,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step108079 : Forces 13 101 11 [1,5,0,2,0,0,4,7,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108080 : Forces 13 101 11 [1,5,10,2,0,0,4,7,0,8,9,3] [] Required := by
  refine collision 2 4 10 12 12 ?_
  decide +kernel

theorem step108081 : Forces 13 101 11 [1,5,0,2,10,0,4,7,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108082 : Forces 13 101 11 [1,5,0,2,0,10,4,7,0,8,9,3] [] Required := by
  refine priced 9999 [(323,p 0x64c4a05a4e292622414834518828c2),(322,p 0x64b4a0524e25262241482c518828c2),(645,p 0x2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step108083 : Forces 13 101 11 [1,5,0,2,0,0,4,7,10,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step56167 : Forces 13 101 10 [1,5,0,2,0,0,4,7,0,8,9,3] [] Required := by
  refine splitGap ?_ step108079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108080⟩, True.intro⟩, step108081⟩, step108082⟩, True.intro⟩, True.intro⟩, step108083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25389 : Forces 13 101 9 [1,5,0,2,0,0,4,7,0,8,0,3] [] Required := by
  refine splitGap ?_ step56162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56163⟩, True.intro⟩, step56164⟩, step56165⟩, True.intro⟩, True.intro⟩, step56166⟩, True.intro⟩, step56167⟩, True.intro⟩
  decide +kernel

theorem step25390 : Forces 13 101 9 [1,5,0,2,0,0,4,7,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step11483 : Forces 13 101 8 [1,5,0,2,0,0,4,7,0,0,0,3] [] Required := by
  refine splitGap ?_ step25384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25385⟩, True.intro⟩, step25386⟩, step25387⟩, True.intro⟩, True.intro⟩, step25388⟩, step25389⟩, step25390⟩, True.intro⟩
  decide +kernel

theorem step11484 : Forces 13 101 8 [1,5,0,2,0,0,4,0,7,0,0,3] [] Required := by
  refine priced 16 [(1,p 0xcb262925ca41c99e39482c518828c2),(1,p 0xcb2629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step25391 : Forces 13 101 9 [1,5,0,2,0,0,4,0,0,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25392 : Forces 13 101 9 [1,5,8,2,0,0,4,0,0,7,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step25393 : Forces 13 101 9 [1,5,0,2,8,0,4,0,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25394 : Forces 13 101 9 [1,5,0,2,0,8,4,0,0,7,0,3] [] Required := by
  refine priced 6 [(1,p 0x64c5a8baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step56168 : Forces 13 101 10 [1,5,0,2,0,0,4,8,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56169 : Forces 13 101 10 [1,5,9,2,0,0,4,8,0,7,0,3] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step56170 : Forces 13 101 10 [1,5,0,2,9,0,4,8,0,7,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step56171 : Forces 13 101 10 [1,5,0,2,0,9,4,8,0,7,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step56172 : Forces 13 101 10 [1,5,0,2,0,0,4,8,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step56173 : Forces 13 101 10 [1,5,0,2,0,0,4,8,0,7,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step25395 : Forces 13 101 9 [1,5,0,2,0,0,4,8,0,7,0,3] [] Required := by
  refine splitGap ?_ step56168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56169⟩, True.intro⟩, step56170⟩, step56171⟩, True.intro⟩, True.intro⟩, step56172⟩, True.intro⟩, step56173⟩, True.intro⟩
  decide +kernel

theorem step25396 : Forces 13 101 9 [1,5,0,2,0,0,4,0,8,7,0,3] [] Required := by
  refine priced 9998 [(270,p 0x64c5a862d25ca41c89e39482c518828c2),(811,p 0x64c5a862d25ca41c89e39482c418820c2),(270,p 0x64c5a862d254941c79e39482c418820c2)] ?_
  decide +kernel

theorem step56174 : Forces 13 101 10 [1,5,0,2,0,0,4,0,0,7,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56175 : Forces 13 101 10 [1,5,9,2,0,0,4,0,0,7,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56176 : Forces 13 101 10 [1,5,0,2,9,0,4,0,0,7,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step108084 : Forces 13 101 11 [1,5,0,2,0,9,4,0,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108085 : Forces 13 101 11 [1,5,10,2,0,9,4,0,0,7,8,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step108086 : Forces 13 101 11 [1,5,0,2,10,9,4,0,0,7,8,3] [] Required := by
  refine priced 10003 [(1429,p 0x1954941c420c2c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step262666 : Forces 13 101 13 [1,5,0,2,0,9,4,10,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262667 : Forces 13 101 13 [1,5,12,2,0,9,4,10,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262668 : Forces 13 101 13 [1,5,0,2,12,9,4,10,0,7,8,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step262669 : Forces 13 101 13 [1,5,0,2,0,9,4,10,12,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174512 : Forces 13 101 12 [1,5,0,2,0,9,4,10,0,7,8,3] [] Required := by
  refine splitGap ?_ step262666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262667⟩, True.intro⟩, step262668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108087 : Forces 13 101 11 [1,5,0,2,0,9,4,10,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174512
  decide +kernel

theorem step108088 : Forces 13 101 11 [1,5,0,2,0,9,4,0,10,7,8,3] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step56177 : Forces 13 101 10 [1,5,0,2,0,9,4,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step108084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108085⟩, True.intro⟩, step108086⟩, True.intro⟩, True.intro⟩, step108087⟩, step108088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108089 : Forces 13 101 11 [1,5,0,2,0,0,4,9,0,7,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108090 : Forces 13 101 11 [1,5,10,2,0,0,4,9,0,7,8,3] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step108091 : Forces 13 101 11 [1,5,0,2,10,0,4,9,0,7,8,3] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831441882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(370,p 0x318c)] ?_
  decide +kernel

theorem step262670 : Forces 13 101 13 [1,5,0,2,0,10,4,9,0,7,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262671 : Forces 13 101 13 [1,5,12,2,0,10,4,9,0,7,8,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step262672 : Forces 13 101 13 [1,5,0,2,12,10,4,9,0,7,8,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step262673 : Forces 13 101 13 [1,5,0,2,0,10,4,9,12,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step174513 : Forces 13 101 12 [1,5,0,2,0,10,4,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step262670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262671⟩, True.intro⟩, step262672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108092 : Forces 13 101 11 [1,5,0,2,0,10,4,9,0,7,8,3] [] Required := by
  refine advance 10 12 ?_ step174513
  decide +kernel

theorem step108093 : Forces 13 101 11 [1,5,0,2,0,0,4,9,10,7,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step56178 : Forces 13 101 10 [1,5,0,2,0,0,4,9,0,7,8,3] [] Required := by
  refine splitGap ?_ step108089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108090⟩, True.intro⟩, step108091⟩, step108092⟩, True.intro⟩, True.intro⟩, step108093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56179 : Forces 13 101 10 [1,5,0,2,0,0,4,0,9,7,8,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25397 : Forces 13 101 9 [1,5,0,2,0,0,4,0,0,7,8,3] [] Required := by
  refine splitGap ?_ step56174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56175⟩, True.intro⟩, step56176⟩, step56177⟩, True.intro⟩, step56178⟩, step56179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11485 : Forces 13 101 8 [1,5,0,2,0,0,4,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step25391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25392⟩, True.intro⟩, step25393⟩, step25394⟩, True.intro⟩, step25395⟩, step25396⟩, True.intro⟩, step25397⟩, True.intro⟩
  decide +kernel

theorem step25398 : Forces 13 101 9 [1,5,0,2,0,0,4,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25399 : Forces 13 101 9 [1,5,8,2,0,0,4,0,0,0,7,3] [] Required := by
  refine collision 2 4 10 12 10 ?_
  decide +kernel

theorem step25400 : Forces 13 101 9 [1,5,0,2,8,0,4,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step56180 : Forces 13 101 10 [1,5,0,2,0,8,4,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step56181 : Forces 13 101 10 [1,5,9,2,0,8,4,0,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step56182 : Forces 13 101 10 [1,5,0,2,9,8,4,0,0,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0x19657250710830841442082c518828c2),(555,p 0x6595c941c420c2c518828c2),(1111,p 0xaa64210)] ?_
  decide +kernel

theorem step174514 : Forces 13 101 12 [1,5,0,2,0,8,4,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174515 : Forces 13 101 12 [1,5,11,2,0,8,4,9,0,0,7,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step174516 : Forces 13 101 12 [1,5,0,2,11,8,4,9,0,0,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step174517 : Forces 13 101 12 [1,5,0,2,0,8,4,9,11,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step174518 : Forces 13 101 12 [1,5,0,2,0,8,4,9,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step108094 : Forces 13 101 11 [1,5,0,2,0,8,4,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step174514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174515⟩, True.intro⟩, step174516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174517⟩, step174518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56183 : Forces 13 101 10 [1,5,0,2,0,8,4,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108094
  decide +kernel

theorem step56184 : Forces 13 101 10 [1,5,0,2,0,8,4,0,9,0,7,3] [] Required := by
  refine priced 25 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x1931492a4a0e25061e394824418820c2),(1,p 0x193149264a0e25061e394824418820c2),(1,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step174519 : Forces 13 101 12 [1,5,0,2,0,8,4,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174520 : Forces 13 101 12 [1,5,11,2,0,8,4,0,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step174521 : Forces 13 101 12 [1,5,0,2,11,8,4,0,0,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step353200 : Forces 13 101 14 [1,5,0,2,0,8,4,11,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353201 : Forces 13 101 14 [1,5,13,2,0,8,4,11,0,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353202 : Forces 13 101 14 [1,5,0,2,13,8,4,11,0,9,7,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step353203 : Forces 13 101 14 [1,5,0,2,0,8,4,11,13,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step262674 : Forces 13 101 13 [1,5,0,2,0,8,4,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step353200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353201⟩, True.intro⟩, step353202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174522 : Forces 13 101 12 [1,5,0,2,0,8,4,11,0,9,7,3] [] Required := by
  refine advance 5 7 ?_ step262674
  decide +kernel

theorem step174523 : Forces 13 101 12 [1,5,0,2,0,8,4,0,11,9,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108095 : Forces 13 101 11 [1,5,0,2,0,8,4,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step174519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174520⟩, True.intro⟩, step174521⟩, True.intro⟩, True.intro⟩, step174522⟩, step174523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56185 : Forces 13 101 10 [1,5,0,2,0,8,4,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108095
  decide +kernel

theorem step25401 : Forces 13 101 9 [1,5,0,2,0,8,4,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step56180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56181⟩, True.intro⟩, step56182⟩, True.intro⟩, True.intro⟩, step56183⟩, step56184⟩, step56185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56186 : Forces 13 101 10 [1,5,0,2,0,0,4,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56187 : Forces 13 101 10 [1,5,9,2,0,0,4,8,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step56188 : Forces 13 101 10 [1,5,0,2,9,0,4,8,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step174524 : Forces 13 101 12 [1,5,0,2,0,9,4,8,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174525 : Forces 13 101 12 [1,5,11,2,0,9,4,8,0,0,7,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step174526 : Forces 13 101 12 [1,5,0,2,11,9,4,8,0,0,7,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step174527 : Forces 13 101 12 [1,5,0,2,0,9,4,8,11,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step174528 : Forces 13 101 12 [1,5,0,2,0,9,4,8,0,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step108096 : Forces 13 101 11 [1,5,0,2,0,9,4,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step174524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174525⟩, True.intro⟩, step174526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174527⟩, step174528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56189 : Forces 13 101 10 [1,5,0,2,0,9,4,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108096
  decide +kernel

theorem step56190 : Forces 13 101 10 [1,5,0,2,0,0,4,8,9,0,7,3] [] Required := by
  refine priced 9999 [(85,p 0x19314918a40c51caa241482c518828c2),(684,p 0x19314918a40a51c9a241482c518828c2),(513,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step174529 : Forces 13 101 12 [1,5,0,2,0,0,4,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174530 : Forces 13 101 12 [1,5,11,2,0,0,4,8,0,9,7,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step174531 : Forces 13 101 12 [1,5,0,2,11,0,4,8,0,9,7,3] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(277,p 0x64b4a0524e44831439882c518828c2),(278,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step353204 : Forces 13 101 14 [1,5,0,2,0,11,4,8,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353205 : Forces 13 101 14 [1,5,13,2,0,11,4,8,0,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353206 : Forces 13 101 14 [1,5,0,2,13,11,4,8,0,9,7,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step353207 : Forces 13 101 14 [1,5,0,2,0,11,4,8,13,9,7,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step262675 : Forces 13 101 13 [1,5,0,2,0,11,4,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step353204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353205⟩, True.intro⟩, step353206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174532 : Forces 13 101 12 [1,5,0,2,0,11,4,8,0,9,7,3] [] Required := by
  refine advance 6 8 ?_ step262675
  decide +kernel

theorem step174533 : Forces 13 101 12 [1,5,0,2,0,0,4,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108097 : Forces 13 101 11 [1,5,0,2,0,0,4,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step174529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174530⟩, True.intro⟩, step174531⟩, step174532⟩, True.intro⟩, True.intro⟩, step174533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56191 : Forces 13 101 10 [1,5,0,2,0,0,4,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108097
  decide +kernel

theorem step25402 : Forces 13 101 9 [1,5,0,2,0,0,4,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step56186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56187⟩, True.intro⟩, step56188⟩, step56189⟩, True.intro⟩, True.intro⟩, step56190⟩, step56191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25403 : Forces 13 101 9 [1,5,0,2,0,0,4,0,8,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x32629254a41c99e39482c518828c2),(1,p 0x32629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step56192 : Forces 13 101 10 [1,5,0,2,0,0,4,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56193 : Forces 13 101 10 [1,5,9,2,0,0,4,0,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56194 : Forces 13 101 10 [1,5,0,2,9,0,4,0,0,8,7,3] [] Required := by
  refine priced 9997 [(508,p 0xcae520e4c831441882c518828c2),(170,p 0xcae520e44831439882c518828c2),(169,p 0xcaa4a0e44731439882c518828c2),(170,p 0xcaa4a0e44731439882c418820c2),(169,p 0xca64a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step174534 : Forces 13 101 12 [1,5,0,2,0,9,4,0,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174535 : Forces 13 101 12 [1,5,11,2,0,9,4,0,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step174536 : Forces 13 101 12 [1,5,0,2,11,9,4,0,0,8,7,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step174537 : Forces 13 101 12 [1,5,0,2,0,9,4,11,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step174538 : Forces 13 101 12 [1,5,0,2,0,9,4,0,11,8,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108098 : Forces 13 101 11 [1,5,0,2,0,9,4,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step174534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174535⟩, True.intro⟩, step174536⟩, True.intro⟩, True.intro⟩, step174537⟩, step174538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56195 : Forces 13 101 10 [1,5,0,2,0,9,4,0,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108098
  decide +kernel

theorem step174539 : Forces 13 101 12 [1,5,0,2,0,0,4,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174540 : Forces 13 101 12 [1,5,11,2,0,0,4,9,0,8,7,3] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step174541 : Forces 13 101 12 [1,5,0,2,11,0,4,9,0,8,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step174542 : Forces 13 101 12 [1,5,0,2,0,11,4,9,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step174543 : Forces 13 101 12 [1,5,0,2,0,0,4,9,11,8,7,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step108099 : Forces 13 101 11 [1,5,0,2,0,0,4,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step174539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174540⟩, True.intro⟩, step174541⟩, step174542⟩, True.intro⟩, True.intro⟩, step174543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56196 : Forces 13 101 10 [1,5,0,2,0,0,4,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108099
  decide +kernel

theorem step56197 : Forces 13 101 10 [1,5,0,2,0,0,4,0,9,8,7,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25404 : Forces 13 101 9 [1,5,0,2,0,0,4,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step56192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56193⟩, True.intro⟩, step56194⟩, step56195⟩, True.intro⟩, step56196⟩, step56197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11486 : Forces 13 101 8 [1,5,0,2,0,0,4,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step25398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25399⟩, True.intro⟩, step25400⟩, step25401⟩, True.intro⟩, step25402⟩, step25403⟩, step25404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4699 : Forces 13 101 7 [1,5,0,2,0,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step11479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11480⟩, True.intro⟩, step11481⟩, step11482⟩, True.intro⟩, step11483⟩, step11484⟩, step11485⟩, step11486⟩, True.intro⟩
  decide +kernel

theorem step1686 : Forces 13 101 6 [1,5,0,2,0,0,4,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step4699
  decide +kernel

theorem step1687 : Forces 13 101 6 [1,0,5,2,0,0,4,0,0,0,0,3] [] Required := by
  refine priced 10001 [(179,p 0x1965964a41c9a241481ca3162882),(90,p 0x1965954941c89e39481ca3162882),(18,p 0x1965954941c89e314818a3122082),(788,p 0x1965954941c89a314818a3122082),(90,p 0x196594c941c89a314818a3122082),(18,p 0x196554c941c89a314818a3122082),(376,p 0x196534c941c896294814a3122082),(18,p 0x1965344841c896294814a3122082),(143,p 0x64a528318c),(215,p 0xc5ac318c),(144,p 0x62d6)] ?_
  decide +kernel

theorem step1688 : Forces 13 101 6 [1,0,0,2,5,0,4,0,0,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x1965964a41c89062883106962882),(66,p 0x1965964941c89062883105962882),(263,p 0x1965964941c89062873105962882),(66,p 0x1965954941c89062873105962882),(197,p 0x1965954941c88e62873105962882),(197,p 0x196594c941c88e62873105922082),(724,p 0x32aa6421018c60a1082)] ?_
  decide +kernel

theorem step1689 : Forces 13 101 6 [1,0,0,2,0,5,4,0,0,0,0,3] [] Required := by
  refine priced 10001 [(143,p 0x1965964c41c620c44829079a3082),(500,p 0x1965954941c4a0c3c72904922082),(143,p 0x196594c941c420c3c72904922082),(285,p 0x196574c941c420c3c72904922082),(143,p 0x196574c841c420c3c72904922082),(286,p 0x196554c841c420c3c62904922082),(214,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step1690 : Forces 13 101 6 [1,0,0,2,0,0,4,5,0,0,0,3] [] Required := by
  refine priced 10000 [(769,p 0x1965931281693934482906962882),(385,p 0xcb299294112c52904922082),(384,p 0x32529418c60a1082),(385,p 0x316b0a1082)] ?_
  decide +kernel

theorem step1691 : Forces 13 101 6 [1,0,0,2,0,0,4,0,5,0,0,3] [] Required := by
  refine priced 10000 [(303,p 0x1964c524c9483933c72906962882),(152,p 0x1964c524c9283933c72905962882),(151,p 0x1964c524b9283933c72905962882),(152,p 0x1964c524b9283933c72905922082),(454,p 0x1964c524a9283933c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4700 : Forces 13 101 7 [1,0,0,2,0,0,4,0,0,5,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step25405 : Forces 13 101 9 [1,6,0,2,0,0,4,0,0,5,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step25406 : Forces 13 101 9 [1,6,8,2,0,0,4,0,0,5,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step25407 : Forces 13 101 9 [1,6,0,2,8,0,4,0,0,5,0,3] [] Required := by
  refine priced 10000 [(556,p 0x64c5a8cae520e4c831439882c518828c2),(555,p 0x64c5a8caa520e44831439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25408 : Forces 13 101 9 [1,6,0,2,0,8,4,0,0,5,0,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a8caa4a0e21061e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step56198 : Forces 13 101 10 [1,6,0,2,0,0,4,8,0,5,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step56199 : Forces 13 101 10 [1,6,9,2,0,0,4,8,0,5,0,3] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step56200 : Forces 13 101 10 [1,6,0,2,9,0,4,8,0,5,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step56201 : Forces 13 101 10 [1,6,0,2,0,9,4,8,0,5,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0x19316a2a4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step56202 : Forces 13 101 10 [1,6,0,2,0,0,4,8,9,5,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step56203 : Forces 13 101 10 [1,6,0,2,0,0,4,8,0,5,9,3] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step25409 : Forces 13 101 9 [1,6,0,2,0,0,4,8,0,5,0,3] [] Required := by
  refine splitGap ?_ step56198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56199⟩, True.intro⟩, step56200⟩, step56201⟩, True.intro⟩, True.intro⟩, step56202⟩, True.intro⟩, step56203⟩, True.intro⟩
  decide +kernel

theorem step25410 : Forces 13 101 9 [1,6,0,2,0,0,4,0,8,5,0,3] [] Required := by
  refine priced 9998 [(270,p 0x64c5a862d25ca41c89e39482c518828c2),(811,p 0x64c5a862d25ca41c89e39482c418820c2),(270,p 0x64c5a862d254941c79e39482c418820c2)] ?_
  decide +kernel

theorem step56204 : Forces 13 101 10 [1,6,0,2,0,0,4,0,0,5,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56205 : Forces 13 101 10 [1,6,9,2,0,0,4,0,0,5,8,3] [] Required := by
  refine collision 2 4 10 12 11 ?_
  decide +kernel

theorem step56206 : Forces 13 101 10 [1,6,0,2,9,0,4,0,0,5,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56207 : Forces 13 101 10 [1,6,0,2,0,9,4,0,0,5,8,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step56208 : Forces 13 101 10 [1,6,0,2,0,0,4,9,0,5,8,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step56209 : Forces 13 101 10 [1,6,0,2,0,0,4,0,9,5,8,3] [] Required := by
  refine priced 80 [(2,p 0x64b41c99e39482c518828c2),(1,p 0x64a41c99e39482c418820c2),(7,p 0x54941c89e39482c418820c2),(1,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step25411 : Forces 13 101 9 [1,6,0,2,0,0,4,0,0,5,8,3] [] Required := by
  refine splitGap ?_ step56204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56205⟩, True.intro⟩, step56206⟩, step56207⟩, True.intro⟩, step56208⟩, step56209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11487 : Forces 13 101 8 [1,6,0,2,0,0,4,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step25405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25406⟩, True.intro⟩, step25407⟩, step25408⟩, True.intro⟩, step25409⟩, step25410⟩, True.intro⟩, step25411⟩, True.intro⟩
  decide +kernel

theorem step4701 : Forces 13 101 7 [1,6,0,2,0,0,4,0,0,5,0,3] [] Required := by
  refine advance 0 2 ?_ step11487
  decide +kernel

theorem step4702 : Forces 13 101 7 [1,0,6,2,0,0,4,0,0,5,0,3] [] Required := by
  refine priced 10004 [(198,p 0xc98b51964c41cba2414820a31a3082),(39,p 0xc98b51964b41c99e39481ca3162882),(237,p 0xc98b5195ca41c89e314818a3162882),(40,p 0xc98b5195c941c89e314818a3122082),(277,p 0xc98b5194c941c89e314814a3122082),(39,p 0xc98b5194c941c89a314814a3122082),(296,p 0xc98b5154c841c89a294814a3122082),(317,p 0x64c5a8aa6420e44d14a4122082)] ?_
  decide +kernel

theorem step4703 : Forces 13 101 7 [1,0,0,2,6,0,4,0,0,5,0,3] [] Required := by
  refine priced 10003 [(526,p 0xc98b51964b41c89062883106962882),(527,p 0xc98b51954a41c88e62873105962882),(701,p 0x325ad418c60a1082)] ?_
  decide +kernel

theorem step4704 : Forces 13 101 7 [1,0,0,2,0,6,4,0,0,5,0,3] [] Required := by
  refine priced 10001 [(164,p 0xc98b51964c41c5a0c44829079a3082),(656,p 0xc98b51954941c420c3c72904922082),(328,p 0xc98b5194c941c420c3c72904922082),(327,p 0xc98b5154c841c420c3c62904922082),(246,p 0xc96b51121070a1082)] ?_
  decide +kernel

theorem step4705 : Forces 13 101 7 [1,0,0,2,0,0,4,6,0,5,0,3] [] Required := by
  refine priced 10004 [(631,p 0xc98b51931281893954482907962882),(90,p 0xc98b5192d281493914482906962882),(180,p 0x19316a1294912c52904922082),(180,p 0x19316a12948f2c52904922082),(811,p 0x316b0a1082)] ?_
  decide +kernel

theorem step4706 : Forces 13 101 7 [1,0,0,2,0,0,4,0,6,5,0,3] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4707 : Forces 13 101 7 [1,0,0,2,0,0,4,0,0,5,6,3] [] Required := by
  refine priced 9 [(1,p 0x32a9483913c72905922082),(1,p 0x26890838f2c529048a1082)] ?_
  decide +kernel

theorem step1692 : Forces 13 101 6 [1,0,0,2,0,0,4,0,0,5,0,3] [] Required := by
  refine splitGap ?_ step4700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4701⟩, step4702⟩, True.intro⟩, step4703⟩, step4704⟩, True.intro⟩, step4705⟩, step4706⟩, True.intro⟩, step4707⟩, True.intro⟩
  decide +kernel

end Pure13L101
