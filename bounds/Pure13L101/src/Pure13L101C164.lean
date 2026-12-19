import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24335 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step24336 : Forces 13 101 9 [1,2,8,0,0,6,7,0,0,5,0,4] [] Required := by
  refine priced 10001 [(275,p 0x64c5a8cae520e29062278e41862083102),(92,p 0x64c5a8caa4a0e21061e68841842082102),(321,p 0x64c5a8caa4a0e21061e58841842082102),(92,p 0x64c5a8ca64a0e21061e58841842082102),(504,p 0x64c5a8aa6420e21061e58841842082102),(1010,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step54576 : Forces 13 101 10 [1,2,0,8,0,6,7,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step54577 : Forces 13 101 10 [1,2,9,8,0,6,7,0,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step105598 : Forces 13 101 11 [1,2,0,8,9,6,7,0,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step105599 : Forces 13 101 11 [1,2,10,8,9,6,7,0,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105600 : Forces 13 101 11 [1,2,0,8,9,6,7,10,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step105601 : Forces 13 101 11 [1,2,0,8,9,6,7,0,10,5,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step105602 : Forces 13 101 11 [1,2,0,8,9,6,7,0,0,5,10,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step54578 : Forces 13 101 10 [1,2,0,8,9,6,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step105598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105600⟩, step105601⟩, True.intro⟩, step105602⟩, True.intro⟩
  decide +kernel

theorem step105603 : Forces 13 101 11 [1,2,0,8,0,6,7,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105604 : Forces 13 101 11 [1,2,10,8,0,6,7,9,0,5,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step105605 : Forces 13 101 11 [1,2,0,8,10,6,7,9,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105606 : Forces 13 101 11 [1,2,0,8,0,6,7,9,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step171041 : Forces 13 101 12 [1,2,0,8,0,6,7,9,0,5,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171042 : Forces 13 101 12 [1,2,11,8,0,6,7,9,0,5,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step171043 : Forces 13 101 12 [1,2,0,8,11,6,7,9,0,5,10,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step171044 : Forces 13 101 12 [1,2,0,8,0,6,7,9,11,5,10,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step105607 : Forces 13 101 11 [1,2,0,8,0,6,7,9,0,5,10,4] [] Required := by
  refine splitGap ?_ step171041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171042⟩, True.intro⟩, step171043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54579 : Forces 13 101 10 [1,2,0,8,0,6,7,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step105603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105604⟩, True.intro⟩, step105605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105606⟩, True.intro⟩, step105607⟩, True.intro⟩
  decide +kernel

theorem step54580 : Forces 13 101 10 [1,2,0,8,0,6,7,0,9,5,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step54581 : Forces 13 101 10 [1,2,0,8,0,6,7,0,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24337 : Forces 13 101 9 [1,2,0,8,0,6,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54577⟩, True.intro⟩, step54578⟩, True.intro⟩, True.intro⟩, step54579⟩, step54580⟩, True.intro⟩, step54581⟩, True.intro⟩
  decide +kernel

theorem step54582 : Forces 13 101 10 [1,2,0,0,8,6,7,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step54583 : Forces 13 101 10 [1,2,9,0,8,6,7,0,0,5,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step54584 : Forces 13 101 10 [1,2,0,9,8,6,7,0,0,5,0,4] [] Required := by
  refine priced 9999 [(333,p 0x3262d4659310716830a41442083c718838c2),(334,p 0xc98b51954941c420c24418820c2),(1000,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step54585 : Forces 13 101 10 [1,2,0,0,8,6,7,9,0,5,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step54586 : Forces 13 101 10 [1,2,0,0,8,6,7,0,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step54587 : Forces 13 101 10 [1,2,0,0,8,6,7,0,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24338 : Forces 13 101 9 [1,2,0,0,8,6,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54583⟩, step54584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54585⟩, step54586⟩, True.intro⟩, step54587⟩, True.intro⟩
  decide +kernel

theorem step54588 : Forces 13 101 10 [1,2,0,0,0,6,7,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step54589 : Forces 13 101 10 [1,2,9,0,0,6,7,8,0,5,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step105608 : Forces 13 101 11 [1,2,0,9,0,6,7,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105609 : Forces 13 101 11 [1,2,10,9,0,6,7,8,0,5,0,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step105610 : Forces 13 101 11 [1,2,0,9,10,6,7,8,0,5,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step105611 : Forces 13 101 11 [1,2,0,9,0,6,7,8,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105612 : Forces 13 101 11 [1,2,0,9,0,6,7,8,0,5,10,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step54590 : Forces 13 101 10 [1,2,0,9,0,6,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step105608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105609⟩, True.intro⟩, step105610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105611⟩, True.intro⟩, step105612⟩, True.intro⟩
  decide +kernel

theorem step54591 : Forces 13 101 10 [1,2,0,0,9,6,7,8,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54592 : Forces 13 101 10 [1,2,0,0,0,6,7,8,9,5,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step54593 : Forces 13 101 10 [1,2,0,0,0,6,7,8,0,5,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step24339 : Forces 13 101 9 [1,2,0,0,0,6,7,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54589⟩, step54590⟩, step54591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54592⟩, True.intro⟩, step54593⟩, True.intro⟩
  decide +kernel

theorem step24340 : Forces 13 101 9 [1,2,0,0,0,6,7,0,8,5,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step24341 : Forces 13 101 9 [1,2,0,0,0,6,7,0,0,5,8,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step11009 : Forces 13 101 8 [1,2,0,0,0,6,7,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24336⟩, step24337⟩, step24338⟩, True.intro⟩, True.intro⟩, step24339⟩, step24340⟩, True.intro⟩, step24341⟩, True.intro⟩
  decide +kernel

theorem step24342 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24343 : Forces 13 101 9 [1,2,8,0,0,6,0,7,0,5,0,4] [] Required := by
  refine priced 10000 [(381,p 0x64c5a8c98941524e62268c41862083102),(762,p 0x64c5a8a94941120e61e58841842082102),(190,p 0x64c5a8a94941120e61a58841842082102),(667,p 0x64c5a8a9294111ce61a2108),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step54594 : Forces 13 101 10 [1,2,0,8,0,6,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54595 : Forces 13 101 10 [1,2,9,8,0,6,0,7,0,5,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step54596 : Forces 13 101 10 [1,2,0,8,9,6,0,7,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step105613 : Forces 13 101 11 [1,2,0,8,0,6,9,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105614 : Forces 13 101 11 [1,2,10,8,0,6,9,7,0,5,0,4] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98940a49c88e520528c2944),(588,p 0xc98b51729281e3148),(589,p 0x3262d429291a2948)] ?_
  decide +kernel

theorem step105615 : Forces 13 101 11 [1,2,0,8,10,6,9,7,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105616 : Forces 13 101 11 [1,2,0,8,0,6,9,7,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105617 : Forces 13 101 11 [1,2,0,8,0,6,9,7,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54597 : Forces 13 101 10 [1,2,0,8,0,6,9,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105614⟩, True.intro⟩, step105615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105616⟩, True.intro⟩, step105617⟩, True.intro⟩
  decide +kernel

theorem step54598 : Forces 13 101 10 [1,2,0,8,0,6,0,7,9,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step105618 : Forces 13 101 11 [1,2,0,8,0,6,0,7,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105619 : Forces 13 101 11 [1,2,10,8,0,6,0,7,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105620 : Forces 13 101 11 [1,2,0,8,10,6,0,7,0,5,9,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step171045 : Forces 13 101 12 [1,2,0,8,0,6,10,7,0,5,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171046 : Forces 13 101 12 [1,2,11,8,0,6,10,7,0,5,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step171047 : Forces 13 101 12 [1,2,0,8,11,6,10,7,0,5,9,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step171048 : Forces 13 101 12 [1,2,0,8,0,6,10,7,11,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step105621 : Forces 13 101 11 [1,2,0,8,0,6,10,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step171045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171046⟩, True.intro⟩, step171047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105622 : Forces 13 101 11 [1,2,0,8,0,6,0,7,10,5,9,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54599 : Forces 13 101 10 [1,2,0,8,0,6,0,7,0,5,9,4] [] Required := by
  refine splitGap ?_ step105618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105619⟩, True.intro⟩, step105620⟩, True.intro⟩, step105621⟩, True.intro⟩, step105622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24344 : Forces 13 101 9 [1,2,0,8,0,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54595⟩, True.intro⟩, step54596⟩, True.intro⟩, step54597⟩, True.intro⟩, step54598⟩, True.intro⟩, step54599⟩, True.intro⟩
  decide +kernel

theorem step54600 : Forces 13 101 10 [1,2,0,0,8,6,0,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105623 : Forces 13 101 11 [1,2,9,0,8,6,0,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step105624 : Forces 13 101 11 [1,2,9,10,8,6,0,7,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step105625 : Forces 13 101 11 [1,2,9,0,8,6,10,7,0,5,0,4] [] Required := by
  refine priced 9998 [(769,p 0x19316a326250292714930949478c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step105626 : Forces 13 101 11 [1,2,9,0,8,6,0,7,10,5,0,4] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a92730839468c41862083102),(2,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step105627 : Forces 13 101 11 [1,2,9,0,8,6,0,7,0,5,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step54601 : Forces 13 101 10 [1,2,9,0,8,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step105624⟩, True.intro⟩, True.intro⟩, step105625⟩, True.intro⟩, step105626⟩, True.intro⟩, step105627⟩, True.intro⟩
  decide +kernel

theorem step54602 : Forces 13 101 10 [1,2,0,9,8,6,0,7,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step54603 : Forces 13 101 10 [1,2,0,0,8,6,9,7,0,5,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step54604 : Forces 13 101 10 [1,2,0,0,8,6,0,7,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step54605 : Forces 13 101 10 [1,2,0,0,8,6,0,7,0,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step24345 : Forces 13 101 9 [1,2,0,0,8,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54601⟩, step54602⟩, True.intro⟩, True.intro⟩, step54603⟩, True.intro⟩, step54604⟩, True.intro⟩, step54605⟩, True.intro⟩
  decide +kernel

theorem step54606 : Forces 13 101 10 [1,2,0,0,0,6,8,7,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step54607 : Forces 13 101 10 [1,2,9,0,0,6,8,7,0,5,0,4] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(833,p 0xc98b51325281a2908)] ?_
  decide +kernel

theorem step105628 : Forces 13 101 11 [1,2,0,9,0,6,8,7,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105629 : Forces 13 101 11 [1,2,10,9,0,6,8,7,0,5,0,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step105630 : Forces 13 101 11 [1,2,0,9,10,6,8,7,0,5,0,4] [] Required := by
  refine priced 12 [(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step105631 : Forces 13 101 11 [1,2,0,9,0,6,8,7,10,5,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step105632 : Forces 13 101 11 [1,2,0,9,0,6,8,7,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step54608 : Forces 13 101 10 [1,2,0,9,0,6,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step105628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105629⟩, True.intro⟩, step105630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105631⟩, True.intro⟩, step105632⟩, True.intro⟩
  decide +kernel

theorem step54609 : Forces 13 101 10 [1,2,0,0,9,6,8,7,0,5,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step54610 : Forces 13 101 10 [1,2,0,0,0,6,8,7,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54611 : Forces 13 101 10 [1,2,0,0,0,6,8,7,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step24346 : Forces 13 101 9 [1,2,0,0,0,6,8,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step54606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54607⟩, step54608⟩, step54609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54610⟩, True.intro⟩, step54611⟩, True.intro⟩
  decide +kernel

theorem step24347 : Forces 13 101 9 [1,2,0,0,0,6,0,7,8,5,0,4] [] Required := by
  refine priced 80 [(3,p 0x64c5a862d231682a49cc44d34618830c2),(2,p 0x64c5a862d231682a49cc44d2c418820c2),(5,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step54612 : Forces 13 101 10 [1,2,0,0,0,6,0,7,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54613 : Forces 13 101 10 [1,2,9,0,0,6,0,7,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105633 : Forces 13 101 11 [1,2,0,9,0,6,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105634 : Forces 13 101 11 [1,2,10,9,0,6,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171049 : Forces 13 101 12 [1,2,0,9,10,6,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171050 : Forces 13 101 12 [1,2,11,9,10,6,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171051 : Forces 13 101 12 [1,2,0,9,10,6,11,7,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step171052 : Forces 13 101 12 [1,2,0,9,10,6,0,7,11,5,8,4] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step105635 : Forces 13 101 11 [1,2,0,9,10,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step171049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171051⟩, True.intro⟩, step171052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105636 : Forces 13 101 11 [1,2,0,9,0,6,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105637 : Forces 13 101 11 [1,2,0,9,0,6,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54614 : Forces 13 101 10 [1,2,0,9,0,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105634⟩, True.intro⟩, step105635⟩, True.intro⟩, step105636⟩, True.intro⟩, step105637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105638 : Forces 13 101 11 [1,2,0,0,9,6,0,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105639 : Forces 13 101 11 [1,2,10,0,9,6,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171053 : Forces 13 101 12 [1,2,0,10,9,6,0,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171054 : Forces 13 101 12 [1,2,11,10,9,6,0,7,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171055 : Forces 13 101 12 [1,2,0,10,9,6,11,7,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step171056 : Forces 13 101 12 [1,2,0,10,9,6,0,7,11,5,8,4] [] Required := by
  refine priced 9999 [(3333,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step105640 : Forces 13 101 11 [1,2,0,10,9,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step171053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171055⟩, True.intro⟩, step171056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105641 : Forces 13 101 11 [1,2,0,0,9,6,10,7,0,5,8,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step105642 : Forces 13 101 11 [1,2,0,0,9,6,0,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54615 : Forces 13 101 10 [1,2,0,0,9,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105639⟩, step105640⟩, True.intro⟩, True.intro⟩, step105641⟩, True.intro⟩, step105642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105643 : Forces 13 101 11 [1,2,0,0,0,6,9,7,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step105644 : Forces 13 101 11 [1,2,10,0,0,6,9,7,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step171057 : Forces 13 101 12 [1,2,0,10,0,6,9,7,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171058 : Forces 13 101 12 [1,2,11,10,0,6,9,7,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171059 : Forces 13 101 12 [1,2,0,10,11,6,9,7,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step171060 : Forces 13 101 12 [1,2,0,10,0,6,9,7,11,5,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step105645 : Forces 13 101 11 [1,2,0,10,0,6,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step171057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171058⟩, True.intro⟩, step171059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105646 : Forces 13 101 11 [1,2,0,0,10,6,9,7,0,5,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step105647 : Forces 13 101 11 [1,2,0,0,0,6,9,7,10,5,8,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step54616 : Forces 13 101 10 [1,2,0,0,0,6,9,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step105643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105644⟩, step105645⟩, step105646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54617 : Forces 13 101 10 [1,2,0,0,0,6,0,7,9,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24348 : Forces 13 101 9 [1,2,0,0,0,6,0,7,0,5,8,4] [] Required := by
  refine splitGap ?_ step54612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54613⟩, step54614⟩, step54615⟩, True.intro⟩, step54616⟩, True.intro⟩, step54617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11010 : Forces 13 101 8 [1,2,0,0,0,6,0,7,0,5,0,4] [] Required := by
  refine splitGap ?_ step24342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24343⟩, step24344⟩, step24345⟩, True.intro⟩, step24346⟩, True.intro⟩, step24347⟩, True.intro⟩, step24348⟩, True.intro⟩
  decide +kernel

theorem step11011 : Forces 13 101 8 [1,2,0,0,0,6,0,0,7,5,0,4] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4aa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step24349 : Forces 13 101 9 [1,2,0,0,0,6,0,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24350 : Forces 13 101 9 [1,2,8,0,0,6,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54618 : Forces 13 101 10 [1,2,0,8,0,6,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54619 : Forces 13 101 10 [1,2,9,8,0,6,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105648 : Forces 13 101 11 [1,2,0,8,9,6,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105649 : Forces 13 101 11 [1,2,10,8,9,6,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105650 : Forces 13 101 11 [1,2,0,8,9,6,10,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step351143 : Forces 13 101 14 [1,2,0,8,9,6,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351144 : Forces 13 101 14 [1,2,13,8,9,6,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351145 : Forces 13 101 14 [1,2,0,8,9,6,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351146 : Forces 13 101 14 [1,2,0,8,9,6,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258640 : Forces 13 101 13 [1,2,0,8,9,6,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351145⟩, True.intro⟩, step351146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171061 : Forces 13 101 12 [1,2,0,8,9,6,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258640
  decide +kernel

theorem step105651 : Forces 13 101 11 [1,2,0,8,9,6,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171061
  decide +kernel

theorem step105652 : Forces 13 101 11 [1,2,0,8,9,6,0,0,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54620 : Forces 13 101 10 [1,2,0,8,9,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105650⟩, step105651⟩, step105652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105653 : Forces 13 101 11 [1,2,0,8,0,6,9,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105654 : Forces 13 101 11 [1,2,10,8,0,6,9,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105655 : Forces 13 101 11 [1,2,0,8,10,6,9,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step351147 : Forces 13 101 14 [1,2,0,8,0,6,9,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351148 : Forces 13 101 14 [1,2,13,8,0,6,9,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351149 : Forces 13 101 14 [1,2,0,8,13,6,9,10,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351150 : Forces 13 101 14 [1,2,0,8,0,6,9,10,13,5,7,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step258641 : Forces 13 101 13 [1,2,0,8,0,6,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351148⟩, True.intro⟩, step351149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171062 : Forces 13 101 12 [1,2,0,8,0,6,9,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258641
  decide +kernel

theorem step105656 : Forces 13 101 11 [1,2,0,8,0,6,9,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171062
  decide +kernel

theorem step105657 : Forces 13 101 11 [1,2,0,8,0,6,9,0,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54621 : Forces 13 101 10 [1,2,0,8,0,6,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105654⟩, True.intro⟩, step105655⟩, True.intro⟩, True.intro⟩, step105656⟩, step105657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105658 : Forces 13 101 11 [1,2,0,8,0,6,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105659 : Forces 13 101 11 [1,2,10,8,0,6,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105660 : Forces 13 101 11 [1,2,0,8,10,6,0,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step105661 : Forces 13 101 11 [1,2,0,8,0,6,10,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105662 : Forces 13 101 11 [1,2,0,8,0,6,0,9,10,5,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step54622 : Forces 13 101 10 [1,2,0,8,0,6,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105659⟩, True.intro⟩, step105660⟩, True.intro⟩, step105661⟩, True.intro⟩, step105662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54623 : Forces 13 101 10 [1,2,0,8,0,6,0,0,9,5,7,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24351 : Forces 13 101 9 [1,2,0,8,0,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54619⟩, True.intro⟩, step54620⟩, True.intro⟩, step54621⟩, step54622⟩, step54623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54624 : Forces 13 101 10 [1,2,0,0,8,6,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step54625 : Forces 13 101 10 [1,2,9,0,8,6,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105663 : Forces 13 101 11 [1,2,0,9,8,6,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105664 : Forces 13 101 11 [1,2,10,9,8,6,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105665 : Forces 13 101 11 [1,2,0,9,8,6,10,0,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step351151 : Forces 13 101 14 [1,2,0,9,8,6,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351152 : Forces 13 101 14 [1,2,13,9,8,6,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351153 : Forces 13 101 14 [1,2,0,9,8,6,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351154 : Forces 13 101 14 [1,2,0,9,8,6,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258642 : Forces 13 101 13 [1,2,0,9,8,6,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351153⟩, True.intro⟩, step351154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171063 : Forces 13 101 12 [1,2,0,9,8,6,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258642
  decide +kernel

theorem step105666 : Forces 13 101 11 [1,2,0,9,8,6,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171063
  decide +kernel

theorem step105667 : Forces 13 101 11 [1,2,0,9,8,6,0,0,10,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0x89e39cc1c318818c2),(3334,p 0x2239ce),(3333,p 0x4210)] ?_
  decide +kernel

theorem step54626 : Forces 13 101 10 [1,2,0,9,8,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105665⟩, step105666⟩, step105667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54627 : Forces 13 101 10 [1,2,0,0,8,6,9,0,0,5,7,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step105668 : Forces 13 101 11 [1,2,0,0,8,6,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105669 : Forces 13 101 11 [1,2,10,0,8,6,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351155 : Forces 13 101 14 [1,2,0,10,8,6,0,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351156 : Forces 13 101 14 [1,2,13,10,8,6,0,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432634 : Forces 13 101 16 [1,2,0,10,8,6,13,9,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432635 : Forces 13 101 16 [1,2,15,10,8,6,13,9,0,5,7,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step432636 : Forces 13 101 16 [1,2,0,10,8,6,13,9,15,5,7,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step404915 : Forces 13 101 15 [1,2,0,10,8,6,13,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step432634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351157 : Forces 13 101 14 [1,2,0,10,8,6,13,9,0,5,7,4] [] Required := by
  refine advance 4 6 ?_ step404915
  decide +kernel

theorem step351158 : Forces 13 101 14 [1,2,0,10,8,6,0,9,13,5,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step258643 : Forces 13 101 13 [1,2,0,10,8,6,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351157⟩, True.intro⟩, step351158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171064 : Forces 13 101 12 [1,2,0,10,8,6,0,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258643
  decide +kernel

theorem step105670 : Forces 13 101 11 [1,2,0,10,8,6,0,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171064
  decide +kernel

theorem step105671 : Forces 13 101 11 [1,2,0,0,8,6,10,9,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105672 : Forces 13 101 11 [1,2,0,0,8,6,0,9,10,5,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step54628 : Forces 13 101 10 [1,2,0,0,8,6,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105669⟩, step105670⟩, True.intro⟩, True.intro⟩, step105671⟩, True.intro⟩, step105672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54629 : Forces 13 101 10 [1,2,0,0,8,6,0,0,9,5,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step24352 : Forces 13 101 9 [1,2,0,0,8,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54625⟩, step54626⟩, True.intro⟩, True.intro⟩, step54627⟩, step54628⟩, step54629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54630 : Forces 13 101 10 [1,2,0,0,0,6,8,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step54631 : Forces 13 101 10 [1,2,9,0,0,6,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105673 : Forces 13 101 11 [1,2,0,9,0,6,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105674 : Forces 13 101 11 [1,2,10,9,0,6,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105675 : Forces 13 101 11 [1,2,0,9,10,6,8,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step351159 : Forces 13 101 14 [1,2,0,9,0,6,8,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351160 : Forces 13 101 14 [1,2,13,9,0,6,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432637 : Forces 13 101 16 [1,2,0,9,13,6,8,10,0,5,7,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432638 : Forces 13 101 16 [1,2,15,9,13,6,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step432639 : Forces 13 101 16 [1,2,0,9,13,6,8,10,15,5,7,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step404916 : Forces 13 101 15 [1,2,0,9,13,6,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step432637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351161 : Forces 13 101 14 [1,2,0,9,13,6,8,10,0,5,7,4] [] Required := by
  refine advance 5 7 ?_ step404916
  decide +kernel

theorem step351162 : Forces 13 101 14 [1,2,0,9,0,6,8,10,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258644 : Forces 13 101 13 [1,2,0,9,0,6,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351160⟩, True.intro⟩, step351161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171065 : Forces 13 101 12 [1,2,0,9,0,6,8,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258644
  decide +kernel

theorem step105676 : Forces 13 101 11 [1,2,0,9,0,6,8,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171065
  decide +kernel

theorem step105677 : Forces 13 101 11 [1,2,0,9,0,6,8,0,10,5,7,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e21061e314824418820c2),(834,p 0x264a0e21061e314824418820c2),(833,p 0x8420314a)] ?_
  decide +kernel

theorem step54632 : Forces 13 101 10 [1,2,0,9,0,6,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105674⟩, True.intro⟩, step105675⟩, True.intro⟩, True.intro⟩, step105676⟩, step105677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54633 : Forces 13 101 10 [1,2,0,0,9,6,8,0,0,5,7,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step105678 : Forces 13 101 11 [1,2,0,0,0,6,8,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step105679 : Forces 13 101 11 [1,2,10,0,0,6,8,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351163 : Forces 13 101 14 [1,2,0,10,0,6,8,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351164 : Forces 13 101 14 [1,2,13,10,0,6,8,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351165 : Forces 13 101 14 [1,2,0,10,13,6,8,9,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step351166 : Forces 13 101 14 [1,2,0,10,0,6,8,9,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258645 : Forces 13 101 13 [1,2,0,10,0,6,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351164⟩, True.intro⟩, step351165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171066 : Forces 13 101 12 [1,2,0,10,0,6,8,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258645
  decide +kernel

theorem step105680 : Forces 13 101 11 [1,2,0,10,0,6,8,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171066
  decide +kernel

theorem step105681 : Forces 13 101 11 [1,2,0,0,10,6,8,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step105682 : Forces 13 101 11 [1,2,0,0,0,6,8,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step54634 : Forces 13 101 10 [1,2,0,0,0,6,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105679⟩, step105680⟩, step105681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54635 : Forces 13 101 10 [1,2,0,0,0,6,8,0,9,5,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step24353 : Forces 13 101 9 [1,2,0,0,0,6,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54631⟩, step54632⟩, step54633⟩, True.intro⟩, True.intro⟩, step54634⟩, step54635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54636 : Forces 13 101 10 [1,2,0,0,0,6,0,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54637 : Forces 13 101 10 [1,2,9,0,0,6,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105683 : Forces 13 101 11 [1,2,0,9,0,6,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105684 : Forces 13 101 11 [1,2,10,9,0,6,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105685 : Forces 13 101 11 [1,2,0,9,10,6,0,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step105686 : Forces 13 101 11 [1,2,0,9,0,6,10,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105687 : Forces 13 101 11 [1,2,0,9,0,6,0,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54638 : Forces 13 101 10 [1,2,0,9,0,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105684⟩, True.intro⟩, step105685⟩, True.intro⟩, step105686⟩, True.intro⟩, step105687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105688 : Forces 13 101 11 [1,2,0,0,9,6,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105689 : Forces 13 101 11 [1,2,10,0,9,6,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351167 : Forces 13 101 14 [1,2,0,10,9,6,0,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351168 : Forces 13 101 14 [1,2,13,10,9,6,0,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351169 : Forces 13 101 14 [1,2,0,10,9,6,13,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351170 : Forces 13 101 14 [1,2,0,10,9,6,0,8,13,5,7,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step258646 : Forces 13 101 13 [1,2,0,10,9,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351169⟩, True.intro⟩, step351170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171067 : Forces 13 101 12 [1,2,0,10,9,6,0,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258646
  decide +kernel

theorem step105690 : Forces 13 101 11 [1,2,0,10,9,6,0,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171067
  decide +kernel

theorem step105691 : Forces 13 101 11 [1,2,0,0,9,6,10,8,0,5,7,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step105692 : Forces 13 101 11 [1,2,0,0,9,6,0,8,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54639 : Forces 13 101 10 [1,2,0,0,9,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105689⟩, step105690⟩, True.intro⟩, True.intro⟩, step105691⟩, True.intro⟩, step105692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105693 : Forces 13 101 11 [1,2,0,0,0,6,9,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step105694 : Forces 13 101 11 [1,2,10,0,0,6,9,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step351171 : Forces 13 101 14 [1,2,0,10,0,6,9,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351172 : Forces 13 101 14 [1,2,13,10,0,6,9,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351173 : Forces 13 101 14 [1,2,0,10,13,6,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step351174 : Forces 13 101 14 [1,2,0,10,0,6,9,8,13,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258647 : Forces 13 101 13 [1,2,0,10,0,6,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351172⟩, True.intro⟩, step351173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171068 : Forces 13 101 12 [1,2,0,10,0,6,9,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258647
  decide +kernel

theorem step105695 : Forces 13 101 11 [1,2,0,10,0,6,9,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171068
  decide +kernel

theorem step105696 : Forces 13 101 11 [1,2,0,0,10,6,9,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step105697 : Forces 13 101 11 [1,2,0,0,0,6,9,8,10,5,7,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54640 : Forces 13 101 10 [1,2,0,0,0,6,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105694⟩, step105695⟩, step105696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54641 : Forces 13 101 10 [1,2,0,0,0,6,0,8,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24354 : Forces 13 101 9 [1,2,0,0,0,6,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step54636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54637⟩, step54638⟩, step54639⟩, True.intro⟩, step54640⟩, True.intro⟩, step54641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24355 : Forces 13 101 9 [1,2,0,0,0,6,0,0,8,5,7,4] [] Required := by
  refine priced 10000 [(417,p 0xba641cc3cd24418820c2),(833,p 0xaa641cc3cd24418820c2),(417,p 0x9a239cc3cd1c318818c2),(416,p 0x99e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step11012 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step24349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24350⟩, step24351⟩, step24352⟩, True.intro⟩, step24353⟩, step24354⟩, step24355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11013 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11014 : Forces 13 101 8 [1,2,7,0,0,0,6,0,0,5,0,4] [] Required := by
  refine priced 10001 [(625,p 0xc98b51954a41c8a258a41852082902),(208,p 0xc98b51954941c89e58841842082102),(209,p 0xc98b5154c841c89e58841842082102),(416,p 0xc98b5154c841c79e58841842082102),(834,p 0xc96b51544841c79a2108)] ?_
  decide +kernel

end Pure13L101
